# Lowest-exposure-first vaccine allocation is asymptotically optimal at high $R_0$

**Model.** A population is split into $n$ groups with population fractions $N_j>0$, $\sum_j N_j=1$. Let $C_{jk}\ge 0$ be the mean contact rate of a member of group $j$ with members of group $k$, where the contact matrix $C$ is irreducible and has no zero row, $\sigma_j>0$ the relative susceptibility and $\eta_j>0$ the relative infectivity of group $j$ ($\sigma_1=\eta_1=1$), and set $D_{jk}=\sigma_j\eta_k C_{jk}/N_k$. A leaky vaccine multiplies susceptibility by $\varepsilon\in(0,1)$. With $S_j,V_j,I_j,R_j$ the unvaccinated-susceptible, vaccinated, infected and recovered fractions in group $j$ and recovery rate $\gamma>0$,

$$S_j'=-\beta S_j\sum_{k}D_{jk}I_k,\qquad V_j'=-\varepsilon\beta V_j\sum_{k}D_{jk}I_k,\qquad I_j'=\beta\,(S_j+\varepsilon V_j)\sum_{k}D_{jk}I_k-\gamma I_j,\qquad R_j'=\gamma I_j .$$

Vaccination happens before the outbreak: an allocation is a vector $\vec v$ with $0\le v_j\le N_j$ and $\sum_j v_j=v$ (total coverage), and $V_j(0)=v_j$. The basic reproduction number is the spectral radius of $\frac{\beta}{\gamma}D$, and $R_0$ is varied through $\beta$ with all other parameters fixed. In the limit of a vanishing initial infection, the infected fractions $z_j$ of the groups are the componentwise greatest solution, with $0\le z_j\le N_j$, of the final size system

$$N_j-z_j=(N_j-v_j)\exp\Big(-\frac{\beta}{\gamma}\sum_{k}D_{jk}z_k\Big)+v_j\exp\Big(-\varepsilon\frac{\beta}{\gamma}\sum_{k}D_{jk}z_k\Big),\qquad 1\le j\le n,$$

and the attack rate is $Z(R_0,\vec v)=\sum_j z_j$. The optimal allocation problem is to minimize $Z(R_0,\vec v)$ over admissible $\vec v$ with fixed total coverage $v$.

**Exposure index.** The exposure index of group $j$ is

$$e_j=\sigma_j\sum_{k=1}^{n}C_{jk}\eta_k .$$

**Lemma (survivors at high transmission).** For every admissible $\vec v$ there is $c>0$ such that, as $\beta\to\infty$,

$$1-Z(\beta,\vec v)=\big(1+O(e^{-c\beta})\big)\sum_{j=1}^{n}\Big[v_j\exp\Big(-\varepsilon\frac{\beta}{\gamma}e_j\Big)+(N_j-v_j)\exp\Big(-\frac{\beta}{\gamma}e_j\Big)\Big].$$

If $v>0$, then for $\vec v=\vec v^{\,*}$ below there is also $c>0$ such that, as $\beta\to\infty$, $\frac{1-Z(\beta,\vec v^{\,*})}{\sum_j v^*_j\exp(-\varepsilon\beta e_j/\gamma)}=1+O(e^{-c\beta})$.

**Theorem (asymptotically optimal allocation).** Order the groups so that $e_1\le e_2\le\dots\le e_n$ and let $j^*$ be the largest index with $\sum_{k\le j^*}N_k\le v$. The allocation that fills the least exposed groups first,

$$\vec v^{\,*}=\Big(N_1,\dots,N_{j^*},\;v-\sum_{k=1}^{j^*}N_k,\;0,\dots,0\Big),$$

is nearly optimal: if $\vec v_{\rm opt}$ minimizes $Z(R_0,\cdot)$, then for some $c>0$

$$E=\frac{Z(R_0,\vec v^{\,*})-Z(R_0,\vec v_{\rm opt})}{1-Z(R_0,\vec v_{\rm opt})}=O(e^{-cR_0}),\qquad R_0\to\infty .$$

## Remarks

**The source's claims beyond the statement above.** Gavish and Katriel (2022, §6(a)) write: "A single infected member of group $k$ infects $M_{jk} = (\beta/\gamma)\sigma_j\eta_kC_{kj}$ individuals of group $k$ throughout its period $\gamma^{-1}$ of infectivity. The matrix $M$ is known as the next generation matrix, and the basic reproductive number $R_0$ is the spectral radius of $M$ [5,35]."

In arXiv:2202.03909v1, Section 2, they write of the exposure index: "We remark that the quantities $e_j$ can be interpreted as proportional to the probabilities per unit time of an individual of group $j$ to be infected, assuming this individual is placed in a population all of whose members are infected."

In arXiv:2202.03909, the source's Lemma 1 (Section 5.3) prints "$\frac{1-Z(\beta,\vec v)}{\sum_{j=1}^n v_j\exp[-\varepsilon\frac{\beta}{\gamma}\cdot e_j]}=1+O(e^{-c\beta})$ as, $\beta\to\infty$" (Lemma 2, in its Appendix A, adds "uniformly in $\vec{v} \in \mathcal{V}$"). Its proof in Appendix A, "setting $w_j(\beta) = \beta(N_j - z_j(\beta))$", reads at (27): "$w_j(\beta) = \left( \beta(N_j - v_j) \exp \left[ -\frac{\beta}{\gamma} \sum_{k=1}^{n} N_k D_{jk} \right] + \beta v_j \exp \left[ -\varepsilon \frac{\beta}{\gamma} \sum_{k=1}^{n} N_k D_{jk} \right] \right) (1 + O(e^{-c\beta})) = \beta v_j \exp \left[ -\varepsilon \frac{\beta}{\gamma} \sum_{k=1}^{n} N_k D_{jk} \right] (1 + O(e^{-c\beta})), \quad 1 \le j \le n$".

## Expansion

At high transmission almost every unvaccinated person is infected, so $z_k\approx N_k$ minus an exponentially small amount and the exponent in the final size system becomes $\frac{\beta}{\gamma}\sum_k D_{jk}N_k=\frac{\beta}{\gamma}e_j$. The unvaccinated survivors of group $j$ are then $(N_j-v_j)e^{-\beta e_j/\gamma}$ and the vaccinated ones $v_je^{-\varepsilon\beta e_j/\gamma}$, each up to a factor $1+O(e^{-c\beta})$, which gives the lemma; the unvaccinated term of one group need not be negligible against the vaccinated term of another, which is why both are kept. Up to a relative error $O(e^{-c\beta})$, $1-Z$ is therefore the affine function $\sum_jN_je^{-\beta e_j/\gamma}+\sum_jv_j\big(e^{-\varepsilon\beta e_j/\gamma}-e^{-\beta e_j/\gamma}\big)$ of $\vec v$, and minimizing $Z$ is the linear program of maximizing $\sum_j v_j\big(e^{-\varepsilon\beta e_j/\gamma}-e^{-\beta e_j/\gamma}\big)$ under $0\le v_j\le N_j$, $\sum_jv_j=v$. For large $\beta$ these coefficients decrease in $e_j$, so the solution is to allocate greedily to the lowest exposure indices; this is $\vec v^{\,*}$. The conclusion is the reverse of the low-$R_0$ intuition of vaccinating the most connected or most susceptible: at high $R_0$ those people are infected anyway (a leaky vaccine only delays them), while a dose given to a little-exposed person most often keeps that person uninfected. In the source's computations for nine age groups with United States contact data and 80% efficacy, $\vec v^{\,*}$ coincides with the computed optimum for $R_0\gtrsim 7.5$ and its relative error is below 1% for $R_0>5.7$; across other countries' contact matrices the 1% threshold falls in $4<R_0<10$.

Statement prerequisites:

- [Basic reproduction number of the next-generation matrix](../../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)
- [Final-size equation (Kermack–McKendrick 1927)](../../../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/final-size-eq.md)

## Sources

- Nir Gavish, Guy Katriel, "Optimal vaccination at high reproductive numbers: sharp transitions and counterintuitive allocations", Proceedings of the Royal Society B: Biological Sciences 289 (2022), 20221525, Section 6(a) (the next generation matrix and $R_0$), <https://doi.org/10.1098/rspb.2022.1525>. Published version of arXiv:2202.03909, cited next; locators there refer to the arXiv version.
- N. Gavish and G. Katriel, "Optimal vaccination at high reproductive numbers: sharp transitions and counter-intuitive allocations", arXiv:2202.03909v1 (2022), Section 2 (exposure index and Theorem 1), Section 5 (model and the basic reproduction number in Section 5.1, final size equations in Section 5.2, Lemma 1 in Section 5.3) and Appendix A (proofs; Lemma 2 and its proof, (27)), <https://doi.org/10.48550/arXiv.2202.03909>.
