# Gaussian expansion of the quenched rate function

This page concerns a T-cell type whose stimulation rates are held fixed while it meets random antigen presenting cells. The large deviation rate function for its activation is then random. The question is how that random rate function behaves to the order of the central limit theorem.

**Setting.** A T-cell meets an antigen presenting cell (APC) displaying $n_c$ constitutive and $n_v$ variable self-peptide types with random copy numbers $Z^c_j$, $Z^v_j$, and $z_f$ copies of a single foreign peptide type. The copy numbers are positive and bounded, i.i.d. within each class ($Z^c_j$ constitutive, $Z^v_j$ variable), the two classes are independent of each other, and all copy numbers are independent of the dissociation rates and bond durations below. For each peptide type $j$ the T-cell receptor has a random dissociation rate $R_j$ (positive, i.i.d. over types), and the bond durations $T_j$ are i.i.d. given the dissociation rates, with conditional mean $\mathbb{E}[T_j\mid R_j]=1/R_j$. A bond gives a stimulus if it lasts longer than a fixed time $t_*$, and by renewal theory the long-run stimulation rate from type $j$ is the random variable $W_j=\mathbb{P}(T_j>t_*\mid R_j)/\mathbb{E}[T_j\mid R_j]$. Receptors are abundant, so rebinding is instantaneous. Let $n_M=n_c\mathbb{E}Z^c_1+n_v\mathbb{E}Z^v_1$ be the expected total number of peptides on the APC and $q_n=(n_M-z_f)/n_M$ (foreign peptides displace self peptides proportionally). The total stimulation rate is

$$G_n(z_f)=q_n\Big(\sum_{j=1}^{n_c}Z^c_jW_j+\sum_{j=n_c+1}^{n_c+n_v}Z^v_jW_j\Big)+z_fW_f,$$

and the T-cell is activated when $G_n(z_f)\ge g_{act}$ for a threshold $g_{act}$. Let $n=n_c+n_v+1\to\infty$ with $n_c/n\to C_1$ and $n_v/n\to C_2$ for constants $C_1,C_2$. The threshold is $g_{act}=an$ for a constant $a$ and lies above the mean, $an>\mathbb E[G_n(z_f)]$. Finally, $z_f/n\to0$. The stimulation rate $W_f$ of the foreign peptide has the law of the $W_j$ and is independent of them and of the copy numbers.

**Notation.** Let $M_c(\vartheta)=\mathbb E[e^{\vartheta Z^c_1W_1}]$, $M_v(\vartheta)=\mathbb E[e^{\vartheta Z^v_1W_1}]$ and $M(\vartheta)=\mathbb E[e^{\vartheta W_1}]$ be the moment generating functions of $Z^c_1W_1$, $Z^v_1W_1$ and $W_1$. Write $\mathbb E^R$ for the conditional expectation given all dissociation rates, that is, given the T-cell's stimulation rates. Let $\Psi^R_n(\vartheta)=\frac1n\ln\mathbb E^R[e^{\vartheta G_n(z_f)}]$ be the conditional scaled log moment generating function. The quenched moment generating functions are $M^R_{c,j}(\vartheta)=\mathbb E^R[e^{\vartheta Z^c_jW_j}]$, $M^R_{v,j}(\vartheta)=\mathbb E^R[e^{\vartheta Z^v_jW_j}]$ and $M^R(\vartheta)=\mathbb E^R[e^{\vartheta W_f}]$. With $\vartheta_n$ solving $(\Psi^R_n)'(\vartheta_n)=a$, the random rate function is $I^R_n(a,z_f)=a\vartheta_n-\Psi^R_n(\vartheta_n)$. Let $g_n$ be the averaged log of the quenched self-peptide moment generating functions,

$$g_n(\vartheta)=\frac{n_c}{n}\mathbb E\big[\ln\mathbb E^R[e^{\vartheta Z^c_1W_1}]\big]+\frac{n_v}{n}\mathbb E\big[\ln\mathbb E^R[e^{\vartheta Z^v_1W_1}]\big],$$

with second derivative $g_n''$. Let $\vartheta^n_0=\vartheta^n_0(a,z_f)$ solve $a-\frac{z_f}{n}W_f=\frac{d}{d\vartheta}g_n(q_n\vartheta)$, and let $I^n_0(a,z_f)=a\vartheta^n_0(a,z_f)-g_n(q_n\vartheta^n_0(a,z_f))$. The fluctuation process is

$$Z_n(\vartheta)=\frac{1}{\sqrt n}\Big[\sum_{j=1}^{n_c}\big(\ln M^R_{c,j}(\vartheta)-\mathbb E[\ln M^R_{c,j}(\vartheta)]\big)+\sum_{j=n_c+1}^{n_c+n_v}\big(\ln M^R_{v,j}(\vartheta)-\mathbb E[\ln M^R_{v,j}(\vartheta)]\big)\Big].$$

$O(1/n)$ denotes a remainder bounded by a constant times $1/n$.

**Theorem.** Assume the products $Z^c_1W_1$, $Z^v_1W_1$ and $W_1$ are non-lattice, not concentrated at a point, and have finite moment generating functions $M_c,M_v,M$ on $\mathbb{R}$. Assume also that $an>\mathbb E^R[G_n(z_f)]$ and $a<\sup_\vartheta\frac{d}{d\vartheta}\Psi^R_n(\vartheta)$ for all $n$, and that $M^R_{c,j}$, $M^R_{v,j}$, $M^R$ are finite on $\mathbb R$. If moreover $g_n''(q_n\vartheta^n_0(a,z_f))>C>0$ for a constant $C$, the random rate function is
$$I^{R}_n(a,z_f)=I^n_0(a,z_f)-\frac{1}{\sqrt n}\,Z_n-\frac{z_f}{n}\,\vartheta^n_0\,W_f+O(1/n),$$
where $Z_n=Z_n(q_n\vartheta^n_0(a,z_f))$ converges weakly, as a process in $a$, to a centred Gaussian process $Z$. Activation probabilities thus fluctuate between T-cell clones by factors of order $e^{\sqrt n\,Z}$.

## Expansion

In the quenched case the log moment generating function is an average of independent random terms. Expanding it around its mean with a Lindeberg–Feller central limit theorem gives the $n^{-1/2}$ Gaussian correction to the rate.

## Sources

- Hannah Mayer, Anton Bovier, "Stochastic Modelling of T-Cell-Activation", arXiv:1304.3786 (2013): Section 3, Theorem 7. <https://doi.org/10.48550/arXiv.1304.3786> Published version: Journal of Mathematical Biology 70 (2014) 99–132, <https://doi.org/10.1007/s00285-014-0759-x>.
