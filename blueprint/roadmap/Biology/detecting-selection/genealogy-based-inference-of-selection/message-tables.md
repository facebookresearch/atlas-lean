# Message Tables

The forward or backward message tables, one message per boundary, with their work counts.
Forward: from the indicator of `present` at boundary `0`, with work `0`, entry `i + 1` is
`messageStep (w i) false` of entry `i`. Backward: from the indicator of state `0` at boundary `K`,
with work `0`, the message at boundary `i` is `messageStep (w i) true` of the one at boundary
`i + 1`; the list runs from boundary `0` to boundary `K`.
