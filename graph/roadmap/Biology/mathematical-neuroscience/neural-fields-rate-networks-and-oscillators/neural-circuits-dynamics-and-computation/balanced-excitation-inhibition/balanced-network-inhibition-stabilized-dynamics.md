# Inhibition-stabilized fast tracking of the two-population balanced state

Linearizing the two-population balanced network yields a Jacobian proportional to $\sqrt{K}$ that is Hurwitz if and only if inhibitory self-damping outpaces recurrent excitatory gain, yielding $O(\tau/\sqrt{K})$ fast tracking even in the inhibition-stabilized regime.

**Theorem.** Consider the linearized population-rate dynamics about a strictly positive balanced fixed point $(m_E, m_I)$ with time constants $\tau_E, \tau_I > 0$ and positive effective population gains $g_E, g_I > 0$:

$$
\begin{pmatrix}\dot{\delta m}_E \\ \dot{\delta m}_I\end{pmatrix} = \sqrt{K}\, M\begin{pmatrix}\delta m_E \\ \delta m_I\end{pmatrix} - \begin{pmatrix}\delta m_E / \tau_E \\ \delta m_I / \tau_I\end{pmatrix}, \qquad M = \begin{pmatrix} g_E J_{EE}/\tau_E & -g_E |J_{EI}|/\tau_E \\ g_I J_{IE}/\tau_I & -g_I |J_{II}|/\tau_I \end{pmatrix}.
$$

In the large-$K$ scaling where the $O(\sqrt{K})$ matrix $M$ dominates:

1. $\det M > 0$, since $|J_{EI}| J_{IE} - J_{EE} |J_{II}| > 0$ automatically under the balance inequality $|J_{EI}|/|J_{II}| > J_{EE}/J_{IE}$.
2. Both eigenvalues of $\sqrt{K} M$ have strictly negative real parts (growing in magnitude as $O(\sqrt{K})$) if and only if

    $$
    \frac{g_E J_{EE}}{\tau_E} < \frac{g_I |J_{II}|}{\tau_I}.
    $$

    In particular, in the *inhibition-stabilized network* regime $g_E J_{EE} > 1/\sqrt{K}$ (where frozen inhibition leaves excitation unstable), feedback inhibition stabilizes the circuit whenever the trace inequality above additionally holds, yielding fast $O(\tau / \sqrt{K})$ relaxation.

**Derivation.** For a $2 \times 2$ real matrix $\sqrt{K} M$, both eigenvalues lie in the open left half-plane if and only if $\det M > 0$ and $\operatorname{tr} M < 0$. Computing $\operatorname{tr} M = g_E J_{EE}/\tau_E - g_I |J_{II}|/\tau_I$ gives the exact stability threshold, and the $\sqrt{K}$ prefactor scales the decay rates proportionally to $\sqrt{K}$.

## Depends on

- [Two-population balance inequalities and emergent linear population response](two-population-balance-conditions-and-linear-response.md)

## Proof depends on

- [Two-population balance inequalities and emergent linear population response](two-population-balance-conditions-and-linear-response.md)

## Sources

- C. van Vreeswijk and H. Sompolinsky, "Chaotic balanced state in a model of cortical circuits," *Neural Computation* 10(6) (1998), 1321–1371, §4. <https://doi.org/10.1162/089976698300017214>
- M. V. Tsodyks, W. E. Skaggs, T. J. Sejnowski, and B. L. McNaughton, "Paradoxical effects of external modulation of inhibitory interneurons," *Journal of Neuroscience* 17(11) (1997), 4382–4388. <https://doi.org/10.1523/JNEUROSCI.17-11-04382.1997>
