# Perron eigenvalue of A+D(p)

This page is about the matrix $A+D(\mathbf p)$ that arises in the WKB analysis of the Morris–Lecar neuron with ion channel noise. It asks whether the matrix has a positive eigenvector, as a non-negative WKB solution needs, and what can be said about the eigenvalue that belongs to it.

**Setting.** In the Morris–Lecar neuron with $N$ two-state sodium channels, $A$ is the generator of the sodium-channel birth–death chain on the number $n=0,\dots,N$ of open sodium channels. $D(\mathbf p)$ is diagonal (voltage drift times $p_v$ plus the potassium contribution), where $\mathbf p=(p_v,p_w)\in\mathbb R^2$ is the conjugate momentum. A transition-rate matrix has nonnegative off-diagonal entries and zero column sums. It is irreducible when every state can be reached from every other state through a chain of positive off-diagonal entries. An eigenvector is positive when all its entries are positive.

**Lemma.** Let $A$ be an irreducible transition-rate matrix (nonnegative off-diagonal entries, zero column sums) and $D(\mathbf p)$ diagonal, smooth in $\mathbf p$, with $D(0)=0$. For each fixed $\mathbf p$, $A+D(\mathbf p)$ has a positive eigenvector $q$ (all entries positive), unique up to a positive scalar factor, so unique under the normalisation $\sum_iq_i=1$; every positive eigenvector spans this one ray. Its eigenvalue $\mathcal H(\mathbf p)$ is real and simple and exceeds the real part of every other eigenvalue.

## Expansion

Adding $\kappa I$, for a scalar $\kappa$ large enough, makes $A+D(\mathbf p)+\kappa I$ nonnegative and irreducible. So the Perron–Frobenius theorem gives a simple dominant eigenvalue with a one-dimensional eigenspace spanned by a positive vector (one positive ray), and no other eigenvalue has a nonnegative eigenvector, shifted back by $\kappa$.

## Sources

- J. M. Newby, "Spontaneous excitability in the Morris–Lecar model with ion channel noise", arXiv:1406.2914 (2014), appendix "Establishing path equivalence", Lemma lem:PF, <https://doi.org/10.48550/arXiv.1406.2914>.
- Published version: J. M. Newby, "Spontaneous Excitability in the Morris–Lecar Model with Ion Channel Noise", SIAM Journal on Applied Dynamical Systems 13 (2014), 1756–1791, <https://doi.org/10.1137/140971385>.
