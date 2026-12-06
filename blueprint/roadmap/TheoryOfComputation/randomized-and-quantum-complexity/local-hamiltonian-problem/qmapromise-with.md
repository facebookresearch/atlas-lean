# QMA promise with thresholds

For functions $c$ and $s$ from bitstrings to real numbers, a
pair $(\Pi_{\mathrm{yes}}, \Pi_{\mathrm{no}})$ of sets of bitstrings satisfies the QMA promise with
completeness $c$ and soundness $s$ when there are polynomials $m$, $a$ and $q$ with natural-number
coefficients and a polynomial-time computable map sending each bitstring $x$ to a list of encoded
2-local quantum gates such that, for every bitstring $x$, writing $N = |x| + m(|x|) + a(|x|)$: the
list has at most $q(|x|)$ gates, each well-formed on $N$ qubits; if $x \in \Pi_{\mathrm{yes}}$,
some state $\psi$ on $m(|x|)$ qubits with squared norm $1$ makes the acceptance probability of the
circuit, applied to the tensor product of the basis state of $x$, $\psi$ and the all-zero state on
$a(|x|)$ qubits, at least $c(x)$; and if $x \in \Pi_{\mathrm{no}}$, every state $\psi$ on $m(|x|)$
qubits with squared norm $1$ makes this acceptance probability at most $s(x)$.

The thresholds may depend on the instance $x$ itself, not only on its length. No relation between
$c$ and $s$, no bound on their values and no computability condition is imposed; error-reduction
results add such conditions as hypotheses. For thresholds that depend only on $|x|$ these are the
completeness and soundness conditions of $\mathrm{QMA}(c, s)$, and $c = 2/3$, $s = 1/3$ gives
`QMAPromise`. No condition is imposed on bitstrings outside
$\Pi_{\mathrm{yes}} \cup \Pi_{\mathrm{no}}$.

## Sources

- C. Marriott and J. Watrous, Quantum Arthur-Merlin games, Computational Complexity 14 (2005), 122-152 (arXiv:cs/0506068), Definition 3.1.
