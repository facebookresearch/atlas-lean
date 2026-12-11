# Signature over an alphabet (algebraic dynamic programming)

A signature over an input
alphabet `A` consists of function symbols `Sym`, each with the list `slots f` of the sorts of its
arguments, in order: an argument is terminal (`Slot.term`), a word over `A`, or an answer
(`Slot.ans`). For instance, the signature of Nussinov's algorithm has `nil : {ε} → Ans`,
`right : Ans × A → Ans`, `pair : A × Ans × A → Ans` and `split : Ans × Ans → Ans`; with words as
terminal arguments, its tree grammar restricts them to the empty word and to single letters.

## Sources

- P. Steffen and R. Giegerich, *Versatile and declarative dynamic programming using pair algebras*, BMC Bioinformatics 6 (2005), 224, section "Algebraic dynamic programming by example".
