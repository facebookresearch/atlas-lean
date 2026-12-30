# Critical siphon

Let $G$ be a finite chemical reaction network on a finite species set $S$, and let $V\subseteq\mathbb R^S$ be the real span of its reaction vectors. A set $Z\subseteq S$ is a **critical siphon** if both conditions hold:

- $Z$ is a siphon: it is nonempty, and every reaction producing any species in $Z$ consumes some species in $Z$.
- There is a vector $z\in\mathbb R_{\ge 0}^S$ with $z_s=0$ if and only if $s\in Z$, whose stoichiometric compatibility class $(z+V)\cap\mathbb R_{\ge 0}^S$ contains an $x$ with $x_s>0$ for every $s\in S$.

## Depends on

- [Siphon](../../siphons-and-binomial-primary-decomposition/siphon-prime-decomposition/is-siphon.md)
- [Stoichiometric subspace](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/stoichiometric-subspace.md)
- [Stoichiometric compatibility class](../../stoichiometric-compatibility-class.md)

## Proof depends on

## Sources

- Manoj Gopalkrishnan, *Catalysis in Reaction Networks*, [arXiv:1006.3627v3](https://arxiv.org/abs/1006.3627v3) (2011), Definitions 2.4–2.5, pp. 4–5, and 4.2, p. 10.
- Journal edition: *Bulletin of Mathematical Biology* 73 (2011), 2962–2982 (not read; unverified).
