# Local testability

A language over any alphabet is locally testable if it is a finite
Boolean combination of the languages $\{x\}$, $xA^*$, $A^*x$ and $A^*xA^*$ for nonempty words
`x`. The Boolean operations, including the constants and complements, are relative to $A^+$,
so the empty word is never accepted. With `allowComplement = false`, only union, intersection
and the constants are allowed: this is positive local testability. See Pin, §5.3.
