# Search Enum

The search of `search`, with fuel `n`, current domains `dom`, partial assignment `asg` and
unassigned variables `U`, listing every assignment it reaches: the values of the picked variable
are all explored and their results concatenated (`List.flatMap`), where `search` stops at the
first success (`List.findSome?`).
