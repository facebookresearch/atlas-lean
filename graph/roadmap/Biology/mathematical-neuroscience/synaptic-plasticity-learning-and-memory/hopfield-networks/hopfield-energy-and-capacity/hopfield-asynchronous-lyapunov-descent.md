# Monotone energy descent and finite-time convergence of asynchronous Hopfield updates

When a binary Hopfield network has symmetric weights and nonnegative self-couplings, every state-changing asynchronous update strictly decreases the Hopfield energy, forcing every fair schedule to reach a fixed point in finitely many flips.

**Theorem.** Let $(W, \theta)$ define an $N$-neuron binary Hopfield network ($N \ge 1$) with symmetric weights ($W_{ij} = W_{ji}$ for all $i, j$) and nonnegative diagonal entries ($W_{ii} \ge 0$ for all $i$). Suppose an asynchronous update at site $i$ flips $s_i$ to $s_i' = -s_i = \operatorname{sgn}(h_i(s))$ (which occurs only when $h_i(s) s_i < 0$), producing state $s'$. Then the exact energy change is

$$
\Delta E = E(s') - E(s) = -2\,\bigl|h_i(s)\bigr| - 2\, W_{ii} < 0.
$$

Because the state space $\{-1, +1\}^N$ is finite of cardinality $2^N$, any asynchronous update sequence undergoes at most $2^N - 1$ flips, and every fair schedule (visiting every site infinitely often) converges to a fixed point in finitely many steps.

**Derivation.** Separating terms in $E(s)$ that contain $s_i$ and using $s_i'^2 = s_i^2 = 1$ together with symmetry $W_{ij} = W_{ji}$ gives

$$
E(s') - E(s) = -(s_i' - s_i)\Bigl(\sum_{j \ne i} W_{ij} s_j - \theta_i\Bigr) = -(s_i' - s_i)\bigl(h_i(s) - W_{ii} s_i\bigr).
$$

Since $s_i' = -s_i$ and $h_i(s) s_i' = |h_i(s)| > 0$, substituting $s_i' - s_i = 2 s_i'$ yields $\Delta E = -2|h_i(s)| - 2 W_{ii} s_i'^2 = -2|h_i(s)| - 2 W_{ii} < 0$. Strict monotonicity forbids revisiting any configuration, so the trajectory must terminate at a fixed point.

## Depends on

- [Binary Hopfield associative memory network and Lyapunov energy](binary-hopfield-network-and-energy.md)
- [Energy descent at zero threshold](../../../../../ComputerScience/machine-learning/neural-networks/hopfield/energy-step-lt.md)
- [Convergence under a fair schedule](../../../../../ComputerScience/machine-learning/neural-networks/hopfield/exists-stable-tail.md)

## Proof depends on

- [Binary Hopfield associative memory network and Lyapunov energy](binary-hopfield-network-and-energy.md)
- [Energy descent at zero threshold](../../../../../ComputerScience/machine-learning/neural-networks/hopfield/energy-step-lt.md)
- [Convergence under a fair schedule](../../../../../ComputerScience/machine-learning/neural-networks/hopfield/exists-stable-tail.md)

## Sources

- J. J. Hopfield, "Neural networks and physical systems with emergent collective computational abilities," *Proceedings of the National Academy of Sciences* 79(8) (1982), 2554–2558. <https://doi.org/10.1073/pnas.79.8.2554>
- J. Bruck, "On the convergence properties of the Hopfield model," *Proceedings of the IEEE* 78(10) (1990), 1579–1585. <https://doi.org/10.1109/5.58341>
