# Boolean and numeral observations in atomic System F

Choose one observation type $O$: the [Church Boolean type](../curry-style-system-f/definable-connectives-and-data-types-in-system-f.md) $\mathsf{Bool}$ or the [Church numeral type](../church-encodings-in-pure-system-f/nat-ty.md) $\mathsf{Nat}$. Let $t,u$ be closed terms of the same type $A$ in [atomic System F](atomic-system-f.md), so $\vdash_{\mathrm{at}}t:A$ and $\vdash_{\mathrm{at}}u:A$ with no term assumptions.

A test $C[\,]:A\vdash O$ is a term context whose hole, represented by a fresh term variable $x$, satisfies $x:A\vdash_{\mathrm{at}} C[x]:O$. Write $C[t]$ for the [capture-avoiding substitution](../scoped-pure-system-f/instantiate-2.md) of $t$ for $x$ in $C[x]$. Contextual equivalence for the chosen observation is the relation

$$
t\simeq_O u : A
\quad\Longleftrightarrow\quad
C[t]\simeq_{\beta\eta} C[u]\quad\text{for every such }C[\,].
$$

The comparison on the right is conversion, not contextual equivalence again. It uses [full $\beta$-reduction](../scoped-pure-system-f/full-step.md) and the $\eta$-laws for functions and polymorphic terms, in either direction and under term constructors: $\lambda x.\,f\,x$ contracts to $f$ for $x$ not free in $f$, and $\Lambda X.\,g[X]$ contracts to $g$ for $X$ not free in $g$.

## Depends on

- [Typing in atomic System F](atomic-system-f.md)
- [System F in Church style](../../normalization-and-logical-relations/system-f-in-church-style.md)
- [Instantiating the newest term binder of a term](../scoped-pure-system-f/instantiate-2.md)
- [One-step full reduction of System F terms](../scoped-pure-system-f/full-step.md)
- [Definable connectives and data types in System F](../curry-style-system-f/definable-connectives-and-data-types-in-system-f.md)
- [Church numerals](../church-encodings-in-pure-system-f/nat-ty.md)

## Proof depends on

None. This is a definition.

## Sources

- Paolo Pistone and Luca Tranchini, [What's Decidable About (Atomic) Polymorphism?](https://drops.dagstuhl.de/storage/00lipics/lipics-vol195-fscd2021/LIPIcs.FSCD.2021.27/LIPIcs.FSCD.2021.27.pdf), FSCD 2021, LIPIcs 195, §2, p. 27:4 (context typing), §5, Notation 10 and Definition 11, p. 27:10, and the two $\eta$ steps in the proof of Lemma 14, p. 27:11.
