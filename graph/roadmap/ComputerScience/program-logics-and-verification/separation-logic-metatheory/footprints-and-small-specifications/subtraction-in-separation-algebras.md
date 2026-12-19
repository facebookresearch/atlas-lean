# Subtraction of a substate in a separation algebra

In a separation algebra, what remains of a state when a substate is taken away is uniquely determined.

**Lemma.** Let $(\Sigma, \bullet, u)$ be a [separation algebra](../abstract-separation-logic/separation-algebras.md), with the
substate relation $\preceq$ defined there. If $\sigma_1 \preceq \sigma_2$, then exactly one state $\sigma$ satisfies
$\sigma \bullet \sigma_1 = \sigma_2$; it is written $\sigma_2 - \sigma_1$.

## Depends on

- [Separation algebras](../abstract-separation-logic/separation-algebras.md)

## Proof depends on

None.

## Expansion

- Such a state exists: $\sigma_1 \preceq \sigma_2$ gives a state $\sigma$ with $\sigma_2 = \sigma_1 \bullet \sigma$, and
  $\sigma \bullet \sigma_1 = \sigma_2$ by commutativity (Raza and Gardner, 2009, arXiv:0903.1032v2, §2.1, proof of Lemma 2.3,
  p. 4).
- It is unique: if $\sigma \bullet \sigma_1 = \sigma_2 = \sigma' \bullet \sigma_1$, then $\sigma_1 \bullet \sigma = \sigma_1 \bullet
  \sigma'$, and since $\sigma_1 \bullet (\cdot)$ is injective, $\sigma = \sigma'$ (Raza and Gardner, 2009, arXiv:0903.1032v2,
  §2.1, proof of Lemma 2.3, p. 4).

## Sources

- M. Raza and P. Gardner, "Footprints in local reasoning", *Logical Methods in Computer Science* 5(2:4), 2009, <https://doi.org/10.2168/LMCS-5(2:4)2009>, arXiv:0903.1032v2 <https://arxiv.org/abs/0903.1032v2>, read in this version, which carries the journal's header and pagination: §2.1, Definitions 2.1 and 2.2 and Lemma 2.3 with its proof, pp. 3–4.
