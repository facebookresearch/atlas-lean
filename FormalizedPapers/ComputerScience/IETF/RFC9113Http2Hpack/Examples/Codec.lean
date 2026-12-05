/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9113Http2Hpack.Codec
import FormalizedPapers.ComputerScience.IETF.RFC9113Http2Hpack.Block

/-! Kernel-checked frame sequences for the downstream codec after the connection preface. -/

set_option autoImplicit false

namespace ProxygenH2Test

attribute [local instance] ProxygenH2.decEqExcept

open ProxygenH2 ProxygenH2.Model

/-- A server codec after the preface and the first SETTINGS frame, with default limits. -/
def codec0 : Codec :=
  ⟨.frameHeader, ⟨0, 0, 0, 0⟩, 0, 100, 0, 0, 0, 16384, 131072, []⟩

/-- HEADERS on stream 1 without END_HEADERS: the first two representations of the RFC 7541
C.3.1 request (`:method: GET`, `:scheme: http`). -/
def headersOpen : List UInt8 := [0, 0, 2, 1, 0, 0, 0, 0, 1, 0x82, 0x86]
/-- DATA on stream 1 with two octets. -/
def data1 : List UInt8 := [0, 0, 2, 0, 0, 0, 0, 0, 1, 0x61, 0x62]
/-- CONTINUATION on stream 1 with END_HEADERS: the rest of C.3.1 (`:path: /`,
`:authority: www.example.com`). -/
def contEnd : List UInt8 := [0, 0, 18, 9, 4, 0, 0, 0, 1, 0x84, 0x41, 0x0f] ++ octets "www.example.com"

/-- `headersOpen`, then `data1` inside the open field block, then `contEnd`, as one octet string. -/
def interleaved : List UInt8 := headersOpen ++ data1 ++ contEnd

/-- Conformance: a DATA frame inside an open field block, read whole, is a PROTOCOL_ERROR. -/
theorem interleaved_whole_rejected :
    (feed codec0 [] [interleaved]).2.2 = .protocolError := by decide +kernel

/-- Divergence (§4.3, §6.2, §6.10): the same octets split inside the DATA payload are
accepted; `onBody(1)` reaches the session before stream 1's headers complete. -/
theorem interleaved_split_accepted :
    (feed codec0 [] [interleaved.take 21, interleaved.drop 21]).2.2 = .noError ∧
    (feed codec0 [] [interleaved.take 21, interleaved.drop 21]).1.events =
      [.body 1 1, .body 1 1, .headersComplete 1] := by decide +kernel

/-- The completed block is the C.3.1 request, which decodes to a valid request (`:method`,
`:scheme`, `:path`, `:authority`), so header validation does not replace `onHeadersComplete`
with a stream error (HTTP2Codec.cpp:493-496). -/
theorem interleaved_block_decodes :
    Model.decodeStreaming 4096 131072 id ⟨[], 0, 0, 4096⟩ ([0x82, 0x86] ++ (contEnd.drop 9)) =
      .ok ([⟨octets ":method", octets "GET"⟩, ⟨octets ":scheme", octets "http"⟩,
        ⟨octets ":path", octets "/"⟩, ⟨octets ":authority", octets "www.example.com"⟩],
        ⟨[⟨octets ":authority", octets "www.example.com"⟩], 57, 1, 4096⟩) := by
  decide +kernel

/-- A DATA frame on stream 0 with payload `ab`. -/
def data0 : List UInt8 := [0, 0, 2, 0, 0, 0, 0, 0, 0, 0x61, 0x62]

/-- Conformance: DATA on stream 0, read whole, is a PROTOCOL_ERROR (§6.1). -/
theorem data_stream0_whole_rejected : (feed codec0 [] [data0]).2.2 = .protocolError := by
  decide +kernel

/-- Divergence (§6.1): split DATA on stream 0 is accepted and delivered as `onBody(0)`. -/
theorem data_stream0_split_accepted :
    (feed codec0 [] [data0.take 10, data0.drop 10]).2.2 = .noError ∧
    (feed codec0 [] [data0.take 10, data0.drop 10]).1.events = [.body 0 1, .body 0 1] := by
  decide +kernel

/-- Conformance: an unexpected CONTINUATION is a PROTOCOL_ERROR. -/
theorem stray_continuation :
    (feed codec0 [] [[0, 0, 1, 9, 4, 0, 0, 0, 1, 0x84]]).2.2 = .protocolError := by decide +kernel

/-- Conformance: HEADERS on stream 1 then HEADERS on stream 3 inside the open block. -/
theorem headers_other_stream :
    (feed codec0 [] [headersOpen ++ [0, 0, 1, 1, 4, 0, 0, 0, 3, 0x82]]).2.2 = .protocolError := by
  decide +kernel

/-- Conformance (§4.2): a 16385-octet frame exceeds the default SETTINGS_MAX_FRAME_SIZE. -/
theorem oversized_frame : (feed codec0 [] [[0, 0x40, 0x01, 6, 0, 0, 0, 0, 0]]).2.2 = .frameSizeError := by
  decide +kernel

/-- The first frame after the preface must be SETTINGS (RFC 9113 §3.4). -/
theorem first_frame_settings :
    (feed { codec0 with state := .expectFirstSettings } [] [headersOpen]).2.2 = .protocolError := by
  decide +kernel

end ProxygenH2Test
