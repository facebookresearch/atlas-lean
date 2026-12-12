# Two-population balance inequalities and emergent linear population response

In the $K \to \infty$ limit of a two-population excitatory–inhibitory network, positive non-saturated balanced firing rates exist uniquely if and only if the coupling and external-drive ratios satisfy a strict ordering, yielding an exactly linear input–output relation.

**Theorem.** Consider the large-$K$ balance equations of the two-population van Vreeswijk–Sompolinsky network with $m_0 > 0$ and strictly positive magnitudes $J_{EE}, |J_{EI}|, J_{IE}, |J_{II}|, E_E, E_I > 0$:

$$
J_{EE} m_E - |J_{EI}| m_I + E_E m_0 = 0, \qquad J_{IE} m_E - |J_{II}| m_I + E_I m_0 = 0.
$$

Assume the determinant condition $|J_{EI}| J_{IE} - J_{EE} |J_{II}| > 0$ (necessary for stability of the balanced fixed point). Then the system admits a unique solution $(m_E, m_I)$ with both rates strictly positive ($m_E > 0$ and $m_I > 0$) if and only if

$$
\frac{E_E}{E_I} > \frac{|J_{EI}|}{|J_{II}|} > \frac{J_{EE}}{J_{IE}}.
$$

When this holds, the macroscopic population rates are exact linear functions of the external drive $m_0$, independent of single-neuron thresholds:

$$
m_E = \frac{|J_{II}| E_E - |J_{EI}| E_I}{|J_{EI}| J_{IE} - J_{EE} |J_{II}|}\, m_0, \qquad m_I = \frac{J_{IE} E_E - J_{EE} E_I}{|J_{EI}| J_{IE} - J_{EE} |J_{II}|}\, m_0.
$$

**Derivation.** Solving the $2 \times 2$ linear system by Cramer's rule with positive denominator $\Delta = |J_{EI}| J_{IE} - J_{EE} |J_{II}| > 0$ (equivalently $|J_{EI}|/|J_{II}| > J_{EE}/J_{IE}$) gives $m_E > 0$ if and only if $E_E/E_I > |J_{EI}|/|J_{II}|$, which automatically implies $E_E/E_I > J_{EE}/J_{IE}$ and hence $m_I > 0$. Drives violating $E_E/E_I > |J_{EI}|/|J_{II}|$ witness the breakdown of the classical balanced state (which holds for all $n \ge 2$ Dale's-law populations).

## Depends on

- [van Vreeswijk–Sompolinsky sparse balanced excitatory–inhibitory network](van-vreeswijk-sompolinsky-balanced-network-model.md)

## Proof depends on

- [van Vreeswijk–Sompolinsky sparse balanced excitatory–inhibitory network](van-vreeswijk-sompolinsky-balanced-network-model.md)

## Sources

- C. van Vreeswijk and H. Sompolinsky, "Chaotic balanced state in a model of cortical circuits," *Neural Computation* 10(6) (1998), 1321–1371, Eqs. (3.7)–(3.10). <https://doi.org/10.1162/089976698300017214>
- C. Baker, V. Zhu, and R. Rosenbaum, "Nonlinear stimulus representations in neural circuits with approximate excitatory-inhibitory balance," *PLoS Computational Biology* 16(9) (2020), e1008192. <https://doi.org/10.1371/journal.pcbi.1008192>
