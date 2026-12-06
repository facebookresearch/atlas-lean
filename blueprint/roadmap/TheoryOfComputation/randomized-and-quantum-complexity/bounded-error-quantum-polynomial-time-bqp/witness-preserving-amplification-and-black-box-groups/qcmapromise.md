# QCMA for promise problems

A pair $(\Pi_{\mathrm{yes}}, \Pi_{\mathrm{no}})$ of sets of
bitstrings is in QCMA when there are polynomials $m$, $a$ and $s$ with natural-number coefficients
and a polynomial-time computable map sending each bitstring $x$ to a list of encoded 2-local
quantum gates such that, for every bitstring $x$, writing $N = |x| + m(|x|) + a(|x|)$: the list
has at most $s(|x|)$ gates, each well-formed on $N$ qubits; if $x \in \Pi_{\mathrm{yes}}$, some
classical witness $w \in \{0,1\}^{m(|x|)}$ makes the acceptance probability of the circuit,
applied to the tensor product of the basis state of $x$, the basis state of $w$ and the all-zero
state on $a(|x|)$ qubits, at least $2/3$; and if $x \in \Pi_{\mathrm{no}}$, every classical witness
$w \in \{0,1\}^{m(|x|)}$ makes this acceptance probability at most $1/3$.

This is `QMAPromise` with the witness state restricted to computational basis states. No
condition is imposed on bitstrings outside $\Pi_{\mathrm{yes}} \cup \Pi_{\mathrm{no}}$.

## Sources

- S. Aaronson and G. Kuperberg, Quantum versus classical proofs and advice, Theory of Computing 3 (2007), 129-157; arXiv:quant-ph/0604056.
