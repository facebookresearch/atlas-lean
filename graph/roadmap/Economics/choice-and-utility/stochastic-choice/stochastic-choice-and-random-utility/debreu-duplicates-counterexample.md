# Debreu duplicates counterexample to the Luce model

Debreu's duplicates example shows that Luce's choice axiom misprices near-identical options: adding a copy of one alternative steals share from an unrelated alternative, contradicting the intuition that a copy should split only its twin's share.

**Setting.** $X=\{x,x',z\}$ and $\rho$ is a positive random choice rule satisfying Luce's choice axiom, with $p(x,x')=\tfrac12$ and $p(x,z)=p(x',z)=a\in(0,1)$; think of $x,x'$ as two recordings of the same piece and $z$ as a different piece.

**Lemma (Debreu 1960).**

$$
\rho(z,X)=\frac{1-a}{1+a}<1-a .
$$

In particular, for $a=\tfrac12$, $\rho(z,X)=\tfrac13$, whereas treating $x'$ as a duplicate of $x$ suggests $\rho(z,X)=\tfrac12$.

**Proof.** By the ratio-scale representation, $v(x)=v(x')$ and $v(x)/v(z)=a/(1-a)$; normalize $v(x)=v(x')=a$, $v(z)=1-a$. Then $\rho(z,X)=(1-a)/(2a+1-a)$, and $(1-a)/(1+a)<1-a$ since $a>0$.

## Depends on

- [Random choice rule](random-choice-rule.md)
- [Luce choice axiom and the ratio-scale representation](luce-choice-axiom-ratio-scale.md)

## Proof depends on

- [Luce choice axiom and the ratio-scale representation](luce-choice-axiom-ratio-scale.md)

## Sources

- Debreu, G. (1960), Review of R. D. Luce, Individual Choice Behavior: A Theoretical Analysis, American Economic Review 50, 186–188.
- Related record (another 1960 review of the same book): [Book Review: Individual choice behavior, a theoretical analysis](https://doi.org/10.1090/s0002-9904-1960-10452-1), Bulletin of the American Mathematical Society 66 (1960), 259–261.
