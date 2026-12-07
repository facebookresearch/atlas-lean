# An indirect store accesses two words

A program consisting of one indirect store
reads the address word `a`, then writes the target held there. In the length-prefixed input
layout the target is the `a`th word of `input.length :: input` (indexing from zero), or zero
if `a` is out of bounds. The program halts after this single instruction.
