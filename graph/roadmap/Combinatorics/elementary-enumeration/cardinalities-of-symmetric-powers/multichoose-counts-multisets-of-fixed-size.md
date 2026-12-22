# Multichoose counts multisets of fixed size

For a finite type with $m$ elements and a natural number $k$, the number of unordered $k$-tuples with repetition is $M(m,k)$, the natural multichoose coefficient (`Nat.multichoose`). Its recursion is $M(m,0)=1$, $M(0,k+1)=0$, and $M(m+1,k+1)=M(m,k+1)+M(m+1,k)$.

Source: Mathlib, [`Sym.card_sym_eq_multichoose`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Sym/Card.lean#L105 "Sym.card_sym_eq_multichoose").
