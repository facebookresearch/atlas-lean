# Validity of parameterized parallel triples

For a component scheme $S$ let $B(n)=\Vert_{i=1}^n S(i,n)$ be its block of size $n\ge 1$. Let $P(n)$ and $Q(n)$ be sets of states of this block, depending on $n$.

The parameterized triple is **valid for partial correctness**, written

$$
\models_{\mathcal F}\{P(n)\}\ B(n)\ \{Q(n)\},
$$

if and only if for every size $n$ and every initial state in $P(n)$, each terminating interleaving of the concrete block $B(n)$ ends in $Q(n)$. An initial state from which no interleaving terminates imposes no condition on $Q(n)$.

## Depends on

- [Instantiation of a parameterized parallel program](parameterized-parallel-programs.md)
- [Owicki–Gries proof system with auxiliary variables](owicki-gries-system-with-auxiliary-variables.md)

## Proof depends on

None.

## Sources

- L. Prensa Nieto, [*Completeness of the Owicki-Gries System for Parameterized Parallel Programs*](https://www-sop.inria.fr/lemme/Leonor.Prensa/publications/Compl.dvi.gz), FMPPTA at IPDPS 2001, author copy, §2.2, pp. 3–4 (concrete execution), §2.3, Definition 2.2, p. 4 (validity). [IEEE proceedings edition](https://doi.org/10.1109/IPDPS.2001.925138), pp. 1534–1541 (not read; unverified).
