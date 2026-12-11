/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.BoundedProof
meta import CSLibExt.Complexity.BoundedProof
meta import CSLibExt.Logics.Modal.Hilbert

/-! # Reuse, order, modal rules, and the exact bit deadline -/
open Cslib.Complexity.BoundedProof Cslib.Modal
private abbrev F := Formula (List Bool)
private def p : F := .atom [true]
private def q : F := .atom [false,true]
private def A : F := .imp p (.imp q p)
private def B : F := .imp A (.imp q A)
private def goalF : F := .imp q A
private def proofBits := proofWord [goalF,B,A]
private def headerF := instanceWord goalF proofBits.length
#guard verify headerF proofBits
#guard !(verify (instanceWord goalF (proofBits.length-1)) proofBits)
#guard !(verify headerF (proofWord [goalF,A]))
#guard !(verify headerF (proofWord [goalF,B]))
#guard !(verify headerF (proofWord [A,B,goalF]))
#guard !(verify (instanceWord p 20) (proofWord [p]))
#guard !(verify (instanceWord p 20) [])
#guard !(verify (headerF++[false]) proofBits)
#guard verify (instanceWord (.box A) 80) (proofWord [.box A,A])
#guard !(verify (instanceWord (.box p) 80) (proofWord [.box p]))
#guard verify (instanceWord (Formula.axiomK p q) 128) (proofWord [Formula.axiomK p q])
#guard verify (instanceWord (.imp p.neg.neg p) 128) (proofWord [.imp p.neg.neg p])
#guard (inspect headerF proofBits).1
#guard !(inspect headerF (proofWord [goalF,B])).1
