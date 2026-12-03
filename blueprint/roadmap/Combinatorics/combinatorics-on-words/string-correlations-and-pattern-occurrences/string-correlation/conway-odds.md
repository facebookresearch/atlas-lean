# Conway's odds for Penney's game

**Conway's odds for Penney's game** (Guibas–Odlyzko, in Odlyzko 1985): for i.i.d. fair
binary letters (each of the two letters has probability `1 / 2` under the probability measure
`ν`) and two nonempty words `A`, `B` over `Bool`, neither a factor of the other,
`P(T_B < T_A) · (BB_2 - BA_2) = P(T_A < T_B) · (AA_2 - AB_2)`; that is, the odds that `B`
appears before `A` are `(AA_2 - AB_2) : (BB_2 - BA_2)`. Here `XY_2` is `corr X Y 2`, which for
such words is Odlyzko's correlation.

## Sources

- Odlyzko (1985), presenting Guibas and Odlyzko (1981); for words of any lengths, Miller (2019), Section 3, equations (3)–(4).
