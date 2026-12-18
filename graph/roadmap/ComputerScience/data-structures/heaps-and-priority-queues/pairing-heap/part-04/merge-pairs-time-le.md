# Merge Pairs time le

For `[LinearOrder α]` and every `hs : List (Hp α)`, the assigned costs
satisfy `TmergePairs hs ≤ Tpass1 hs + Tpass2 (pass1 hs)`. There is no
invariant or nonemptiness premise, and the statement is not a claim about
total runtime.

Reference: T. Nipkow (ed.), *Functional Data Structures and Algorithms*,
ACM Books, 2025, Exercise 23.1, part 2; `TmergePairs` itself uses the cost
convention defined in this file.
