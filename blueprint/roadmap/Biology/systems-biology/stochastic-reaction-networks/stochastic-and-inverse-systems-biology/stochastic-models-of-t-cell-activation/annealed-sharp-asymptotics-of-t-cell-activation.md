# Annealed sharp asymptotics of T-cell activation

This page concerns a T-cell that sums the stimuli it receives from the self and foreign peptides presented by an antigen presenting cell. It asks how likely it is that the total stimulation rate exceeds a threshold of order $n$, averaged over both the T-cell and the presenting cell.

**Setting.** A T-cell meets an antigen presenting cell (APC) displaying $n_c$ constitutive and $n_v$ variable self-peptide types with random copy numbers $Z^c_j$, $Z^v_j$, and $z_f$ copies of a single foreign peptide type. The copy numbers are positive and bounded, i.i.d. within each class ($Z^c_j$ constitutive, $Z^v_j$ variable), the two classes are independent of each other, and all copy numbers are independent of the dissociation rates and bond durations below. For each peptide type $j$ the T-cell receptor has a random dissociation rate $R_j$ (positive, i.i.d. over types), and the bond durations $T_j$ are i.i.d. given the dissociation rates, with conditional mean $\mathbb{E}[T_j\mid R_j]=1/R_j$. A bond gives a stimulus if it lasts longer than a fixed time $t_*$, and by renewal theory the long-run stimulation rate from type $j$ is the random variable $W_j=\mathbb{P}(T_j>t_*\mid R_j)/\mathbb{E}[T_j\mid R_j]$. Receptors are abundant, so rebinding is instantaneous. Let $n_M=n_c\mathbb{E}Z^c_1+n_v\mathbb{E}Z^v_1$ be the expected total number of peptides on the APC and $q_n=(n_M-z_f)/n_M$ (foreign peptides displace self peptides proportionally). The total stimulation rate is

$$G_n(z_f)=q_n\Big(\sum_{j=1}^{n_c}Z^c_jW_j+\sum_{j=n_c+1}^{n_c+n_v}Z^v_jW_j\Big)+z_fW_f,$$

and the T-cell is activated when $G_n(z_f)\ge g_{act}$ for a threshold $g_{act}$. Let $n=n_c+n_v+1\to\infty$ with $n_c/n\to C_1$ and $n_v/n\to C_2$ for constants $C_1,C_2$. The threshold is $g_{act}=an$ for a constant $a$ and lies above the mean, $an>\mathbb E[G_n(z_f)]$. Finally, $z_f/n\to0$. The stimulation rate $W_f$ of the foreign peptide has the law of the $W_j$ and is independent of them and of the copy numbers.

**Notation.** Let $M_c(\vartheta)=\mathbb E[e^{\vartheta Z^c_1W_1}]$, $M_v(\vartheta)=\mathbb E[e^{\vartheta Z^v_1W_1}]$ and $M(\vartheta)=\mathbb E[e^{\vartheta W_1}]$ be the moment generating functions of $Z^c_1W_1$, $Z^v_1W_1$ and $W_1$. Let $\Psi_n(\vartheta)=\frac1n\ln\mathbb E[e^{\vartheta G_n(z_f)}]$ be the scaled log moment generating function of $G_n(z_f)$, with derivatives $\Psi_n'$ and $\Psi_n''$. Let $\Lambda(\vartheta)=C_1\ln M_c(\vartheta)+C_2\ln M_v(\vartheta)$ be the limiting scaled log moment generating function of the self-peptide part, with derivative $\Lambda'$; in particular $\Lambda'(0)=C_1\mathbb E[Z^c_1W_1]+C_2\mathbb E[Z^v_1W_1]$. The quantity $\sigma_n>0$ is the positive square root of $\sigma_n^2$, $\ln$ is the natural logarithm, and $o(1)$ denotes a term that tends to $0$ as $n\to\infty$.

**Theorem.** Assume the products $Z^c_1W_1$, $Z^v_1W_1$ and $W_1$ are non-lattice, not concentrated at a point, and have finite moment generating functions $M_c,M_v,M$ on $\mathbb{R}$. Assume also that $a$ is below the supremum of the derivative of the scaled log moment generating function $\Psi_n$ for all $n$, and that $a$ lies strictly inside the upper-tail range of $\Lambda'$, that is, $\Lambda'(0)<a<\sup_{\vartheta}\Lambda'(\vartheta)$. With $\vartheta_n$ solving $\Psi_n'(\vartheta_n)=a$ and $\sigma_n^2=\Psi_n''(\vartheta_n)$,
$$\mathbb{P}\big(G_n(z_f)\ge an\big)=\frac{e^{-nI_n(a,z_f)}}{\vartheta_n\sigma_n\sqrt{2\pi n}}\,(1+o(1)),$$
$$I_n(a,z_f)=a\vartheta_n-\frac{n_c}{n}\ln M_c(q_n\vartheta_n)-\frac{n_v}{n}\ln M_v(q_n\vartheta_n)-\frac1n\ln M(z_f\vartheta_n).$$

## Expansion

Activation must be rare, so its probability is a large deviation event. Cramér's theorem alone leaves a multiplicative error $e^{o(n)}$ that is too coarse to compare activation curves. For that reason, the proof uses the Chaganty–Sethuraman sharp large deviation theorem for independent, non-identically distributed sums, which is a Bahadur–Rao type expansion. Its conditions reduce to bounded log moment generating functions near the origin, a non-degenerate variance and decay of the characteristic function away from the tilting point. These conditions hold under the non-lattice and finite-moment assumptions.

## Sources

- Hannah Mayer, Anton Bovier, "Stochastic Modelling of T-Cell-Activation", arXiv:1304.3786 (2013): Section 3, Theorem 5. <https://doi.org/10.48550/arXiv.1304.3786> Published version: Journal of Mathematical Biology 70 (2014) 99–132, <https://doi.org/10.1007/s00285-014-0759-x>.
