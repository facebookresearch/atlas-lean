# Conditional square-root running time of Pollard rho for discrete logarithms

Let $g$ have prime order $r$, let $h\in\langle g\rangle$, and fix a Pollard-rho walk. Let $D\subseteq\langle g\rangle$ be the set of *distinguished points*, determined by an easily checked property of a group element's binary representation, and put $\theta=|D|/r$. Start walks one after another at $g^{a_0}h^{b_0}$ with $a_0,b_0$ chosen independently and uniformly modulo $r$; run each walk until it reaches $D$ and store the endpoint with its coefficients. Stop when two walks reach the same distinguished point, then recover the discrete logarithm from their coefficient collision when their $h$-coefficients differ.

Assume the following explicit performance hypotheses for this randomized attempt:

1. before the first collision, no walk cycles or contributes wasted walk updates, and the expected number of walk updates before that collision is $\sqrt{\pi r/2}$;
2. after the first collision, the expected number of additional walk updates before both paths reach the same distinguished point is $2/\theta$;
3. at the detected collision, the two $h$-coefficients are independent and uniformly distributed modulo $r$.

If also $\theta>\log(r)/\sqrt r$, then the expected number of walk updates is

$$
\sqrt{\frac{\pi r}{2}}+\frac{2}{\theta}
=\left(\sqrt{\frac\pi2}+o(1)\right)\sqrt r,
$$

and the recovery step fails with probability $1/r$.

These explicit hypotheses isolate the random-walk model that Galbraith packages as Heuristic 14.2.15 and uses in Theorem 14.2.16; they are assumptions, not claims about every deterministic rho walk. Galbraith's cost convention counts one group operation for each call to the walk function. It does not separately charge the exponentiations that form fresh starting points or the precomputation of the multipliers $g_j$, and it is not a bit-complexity bound.

## Depends on

- [Pollard rho walks for discrete logarithms](pollard-rho-discrete-logarithm-walk.md)
- [Recovering a discrete logarithm from a Pollard-rho collision](pollard-rho-discrete-logarithm-collision-recovery.md)

## Proof depends on

None.

## Informally uses

- [The exact collision probability](../../../hash-functions/birthday-bound/collision-prob-eq.md)

## Sources

- S. D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press, 2012, doi:10.1017/CBO9781139012843; numbering from the author's extended and corrected version 2.0 Chapter 14, <https://www.math.auckland.ac.nz/~sgal018/crypto-book/crypto-book.html>, read December 12, 2026, Definition 14.2.11, Lemma 14.2.14, Heuristic 14.2.15 with the conditions stated before it, Theorem 14.2.16 with its proof, and the discussion in Section 14.2.5, printed pp. 293–296.
