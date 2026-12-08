# Injective closed-range maps

Let $K$ and $L$ be nontrivially normed fields with mutually inverse isometric ring homomorphisms $\sigma:K\to L$ and $\tau:L\to K$. Let $E$ and $F$ be Banach spaces over $K$ and $L$, respectively, and let $f:E\to F$ be a continuous $\sigma$-semilinear map. If $f$ is injective and its range is closed in $F$, its range corestriction is a continuous $\sigma$-semilinear equivalence $E\simeq\operatorname{ran}f$. Its forward map is $x\mapsto f(x)$ regarded as a point of $\operatorname{ran}f$, and its inverse is continuous and $\tau$-semilinear.

## Idea

A closed-range map need not be injective. For a bounded operator $T:E\to F$ between Hilbert spaces, put $M=(\ker T)^\perp$ and $R=\operatorname{ran}T$. The restriction $S=T\circ i_M$ is [injective](../injective-comp-subtype-l-orthogonal-comp.md) and [has the same range as $T$](../range-comp-subtype-l-orthogonal-compleme.md). The space $M$ is closed in $E$, hence complete.

When $R$ is closed, the range equivalence applied to $S$ identifies $M$ continuously and linearly with the actual range $R$, not its closure. Its forward map is $x\mapsto Tx$ into $R$. Thus its inverse $Q:R\to M$ satisfies $TQy=y$ for $y\in R$ and $Q(Tx)=x$ for $x\in M$. The anti-Lipschitz estimate for $S$, evaluated at $x$ and $0$, gives $\|x\|\le A\|Tx\|$. Taking $c=1/\max\{1,A\}$ gives the positive lower bound $\|Tx\|\ge c\|x\|$ also in the zero-space case. Conversely, a positive lower bound gives the anti-Lipschitz estimate on differences and therefore closed range.

## Statements

- [A closed-range injective map gives an equivalence onto its range](closed-range-equivalence.md)
- [An injective bounded linear map has closed range exactly when it is anti-Lipschitz](closed-range-iff-antilipschitz.md)

## Sources

- R. E. Showalter, [*Closed Range Theorem*](http://www.math.oregonstate.edu/~show/docs/192_closed_range.pdf), Lemma 0.1(1), (3) and the proof, p. 1, for the Hilbert restriction and inverse estimate under the Riesz identification of the target dual.
- Haim Brezis, [*Functional Analysis, Sobolev Spaces and Partial Differential Equations*](https://doi.org/10.1007/978-0-387-70914-7), Springer (2011), §2.7, Remark 18, p. 47, for the closed-range estimate by distance to the kernel.
