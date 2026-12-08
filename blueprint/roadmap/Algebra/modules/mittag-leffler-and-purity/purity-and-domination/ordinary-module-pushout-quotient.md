# Ordinary module pushout quotient

Let $R$ be a commutative unital ring and let $f:P\to M$ and $g:P\to Q$ be
$R$-linear maps. Write $\delta:P\to Q\oplus M$ for $x\mapsto(gx,-fx)$.
The quotient $T=(Q\oplus M)/\operatorname{im}\delta$, with its two
canonical maps $j_Q:Q\to T$ and $j_M:M\to T$, is a pushout of $f$ and $g$.
Neither map out of $P$ is required to be injective or surjective.

## Proof sketch

The relation $j_Qg=j_Mf$ holds by construction. A pair of linear maps from
$Q$ and $M$ to a module that agree on $P$ induces a map from $Q\oplus M$
killing $\operatorname{im}\delta$. It descends uniquely to $T$; its two
restrictions give the original pair. This is the pushout property.

## Sources

- [The Stacks Project, Algebra, quotient construction for the module pushout](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L20782-L20803)
