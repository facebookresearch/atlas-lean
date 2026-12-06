# Microcanonical law on a finite energy shell

Fix a finite set $X$ of microstates, an energy $E:X\to\mathbb R$ and an **attained** energy $u$. Its exact energy shell is $A_u=\{x\in X:E(x)=u\}$ and its multiplicity is $g_u=|A_u|>0$. The microcanonical law at $u$ is the probability mass function on the original state space $X$ given by

$$
\mu_u(x)=\begin{cases}1/g_u,&x\in A_u,\\0,&x\notin A_u.\end{cases}
$$

Thus a microstate is the argument of the probability function, while a shell is a set of such arguments. The constraint is exact equality of energies, not an energy window. If $u$ is unattained there is no uniform probability law on that shell; this definition supplies no such law.

## Entropy

With real weights and $0\log 0=0$, the Shannon entropy of $\mu_u$ is $\log g_u$ in nats.

## Expansion

Statement prerequisites:

None. The definition uses only a finite energy map, the cardinality of one nonempty fiber and real arithmetic.

Proof prerequisites:

- [Shannon entropy of a finite distribution](../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/shannon-entropy.md): the entropy in nats.

## Remarks

The source's claims beyond the statement above. Tong defines the entropy of the shell with Boltzmann's constant, $S = k_B \log \Omega(E)$ (§1.2.1, equation (1.2)), and the entropy of a probability distribution $p(n)$ over the states as $S = -k_B \sum_n p(n) \log p(n)$ (§1.3.3, equation (1.30)).

## Sources

- David Tong, *Statistical Physics*, [§1.2, “The Microcanonical Ensemble,” equation (1.1)](https://www.damtp.cam.ac.uk/user/tong/statphys/statmechhtml/S1.html#SS2) and [§1.2.1, equation (1.2)](https://www.damtp.cam.ac.uk/user/tong/statphys/statmechhtml/S1.html#SS2.SSS1), for equiprobability on the occupied shell, zero mass elsewhere and its entropy.
- On a finite discrete state space the [uniform measure on a finset and its singleton masses](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Distributions/Uniform.lean#L193-L209), applied to $A_u$, give these probabilities. The attained-energy hypothesis makes the measure a probability measure rather than the zero measure of an empty shell.
- Tong, [§1.3.3, equation (1.30) and the uniform-shell specialization](https://www.damtp.cam.ac.uk/user/tong/statphys/statmechhtml/S1.html#SS3.SSS3).
