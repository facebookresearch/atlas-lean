# Cohen structure theorem

Let $(R, \mathfrak m)$ be a local ring that is complete, meaning that $R \to
\varprojlim_n R/\mathfrak m^n$ is an isomorphism, and whose maximal ideal is finitely generated.
Then $R$ is isomorphic to a quotient

$$
\Lambda[[x_1, \ldots, x_n]]/I
$$

of a power series ring in finitely many variables, where $\Lambda$ is either a field or a
[Cohen ring](cohen-ring.md). Such an $R$ is Noetherian.

When the residue field has characteristic $0$, or has characteristic $p$ with $p = 0$ in $R$, the
coefficient ring constructed in the proof is a field mapping isomorphically onto the residue field,
and $\Lambda$ can be taken to be that field.

## Proof sketch

First one builds a coefficient ring $\Lambda \subseteq R$, a complete local subring mapping onto
the residue field with maximal ideal $p\Lambda$, by lifting the residue field successively to
$R/\mathfrak m^n$ using formal smoothness of field extensions over the prime field (or of
$\Lambda/p^n$ over $\mathbb Z/p^n$). Then a finite generating set $x_1, \ldots, x_n$ of
$\mathfrak m$ gives a map $\Lambda[[x_1, \ldots, x_n]] \to R$, which is surjective by
completeness.

## Expansion

A good expansion of this node links, under Depends on, each notion its statement is built from that has no page of its own: local rings; power series rings. It also links, under Proof depends on, the results its proof uses that have no page of their own: formal smoothness of a field of characteristic $0$ over $\mathbb Q$ (Stacks Proposition 10.158.9); formal smoothness of $\Lambda/p^n\Lambda$ over $\mathbb Z/p^n\mathbb Z$ for a Cohen ring $\Lambda$ (Stacks Lemma 10.160.7).

## Depends on

- [Cohen ring](cohen-ring.md)
- [Adically complete modules](adically-complete-module.md)

## Sources

- The Stacks Project, Section 10.160 (The Cohen structure theorem), Definition 10.160.1,
  Theorem 10.160.8 and Lemmas 10.160.3 and 10.160.10, <https://stacks.math.columbia.edu/tag/0323>.
