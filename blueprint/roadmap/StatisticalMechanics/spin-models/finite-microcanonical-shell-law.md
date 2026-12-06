# Microcanonical law on a finite energy shell

Fix a finite set $X$ of microstates, an energy $E:X\to\mathbb R$ and an **attained** energy $u$. Its exact energy shell is $A_u=\{x\in X:E(x)=u\}$ and its multiplicity is $g_u=|A_u|>0$. The microcanonical law at $u$ is the probability mass function on the original state space $X$ given by

$$
\mu_u(x)=\begin{cases}1/g_u,&x\in A_u,\\0,&x\notin A_u.\end{cases}
$$

Thus a microstate is the argument of the probability function, while a shell is a set of such arguments. The constraint is exact equality of energies, not an energy window. If $u$ is unattained there is no uniform probability law on that shell; this definition supplies no such law.

## Normalization and entropy

The masses are nonnegative, and their sum is $g_u(1/g_u)=1$. For any subset $B\subseteq X$, summing the masses in $B$ gives $\mu_u(B)=|B\cap A_u|/g_u$. In particular $\mu_u(A_u)=1$, even when a single state in that shell has mass much smaller than one. Summing the Gibbs entropy with $k_B>0$ and $0\log 0=0$ gives

$$
-k_B\sum_{x\in X}\mu_u(x)\log\mu_u(x)=k_B\log g_u.
$$

For a singleton shell this is zero. A shell of $g_u>1$ states has positive entropy even though its energy is certain. Choosing this uniform law for an isolated equilibrium preparation is a physical postulate; the normalization and entropy calculation follow from the specified law.

## Expansion

Statement prerequisites:

None. The definition uses only a finite energy map, the cardinality of one nonempty fiber and real arithmetic.

Proof prerequisites:

- [Shannon entropy of a finite distribution](../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/shannon-entropy.md): multiply the entropy in nats by $k_B$.

## Sources

- David Tong, *Statistical Physics*, [§1.2, “The Microcanonical Ensemble,” equation (1.1)](https://www.damtp.cam.ac.uk/user/tong/statphys/statmechhtml/S1.html#SS2) and [§1.2.1, equation (1.2)](https://www.damtp.cam.ac.uk/user/tong/statphys/statmechhtml/S1.html#SS2.SSS1), for equiprobability on the occupied shell, zero mass elsewhere and its entropy.
- On a finite discrete state space the [uniform measure on a finset and its singleton masses](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Distributions/Uniform.lean#L193-L209), applied to $A_u$, give these probabilities. The attained-energy hypothesis makes the measure a probability measure rather than the zero measure of an empty shell.
- Tong, [§1.3.3, equation (1.30) and the uniform-shell specialization](https://www.damtp.cam.ac.uk/user/tong/statphys/statmechhtml/S1.html#SS3.SSS3).
