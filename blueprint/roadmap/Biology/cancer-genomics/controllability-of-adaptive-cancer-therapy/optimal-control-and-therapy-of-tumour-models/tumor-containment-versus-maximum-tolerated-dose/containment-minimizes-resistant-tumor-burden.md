# Containment minimizes resistant tumor burden

This page considers a tumor made of treatment-sensitive and fully resistant cells. It compares the resistant population over time under four treatments: no treatment, containment at the maximal tolerable size, the maximal tolerated dose (MTD), and any treatment that uses the maximal dose once the tumor exceeds its tolerable size.

**Model.** A tumor consists of treatment-sensitive cells $S$ and fully resistant cells $R$, with total size $N=S+R$, under a treatment level $L(t)\in[0,L_{\max}]$ that is strongly piecewise $C^1$ (there are times $0=t_0<t_1<\dots<t_m$ such that on each $[t_k,t_{k+1})$ and on $[t_m,\infty)$, $L$ coincides with a $C^1$ function defined on a neighbourhood of that interval):

$$\frac{dN}{dt}=f_N(N,R,L),\qquad \frac{dR}{dt}=f_R(N,R),$$

where, on $R_0\le R\le N\le N_{\rm crit}$, $f_N$ is non-increasing in $L$ and positive when $L=0$ (untreated tumors grow), and $f_R$ is positive and non-increasing in $N$ (resistant cells always grow, but more slowly in larger tumors: competition); moreover $f_N$ and $f_R$ are $C^1$ on a neighbourhood of $\{R_0\le R\le N\le N_{\rm crit},\ 0\le L\le L_{\max}\}$, and $R(t)<N(t)$ for all $t$. No monotonicity of the sensitive growth rate in $R$ is assumed, so Norton–Simon chemotherapy models and mutations from sensitive to resistant cells are included. Here $L_{\max}$ is the treatment level of the maximal tolerated dose. Treatment fails when $N$ exceeds a tolerable size $N_{\rm tol}\ge N_0$; the patient dies at $N_{\rm crit}\ge N_{\rm tol}$.

Treatments: *no treatment* ($L\equiv0$); *MTD* ($L\equiv L_{\max}$); *containment at $N_{\rm tol}$* (no treatment until $N=N_{\rm tol}$, then the dose that keeps $dN/dt=0$ while possible, then $L_{\max}$); and an arbitrary *alternative* treatment with $L=L_{\max}$ whenever $N>N_{\rm tol}$. For a treatment $X\in\{{\rm noTreat},{\rm Cont},{\rm alt},{\rm MTD}\}$, $R_X(t)$ is its resistant population at time $t$. All compared treatments start from the same initial condition $(R(0),N(0))=(R_0,N_0)$.

**Proposition.** For all $t\ge0$, $R_{\rm noTreat}(t)\le R_{\rm Cont}(t)\le R_{\rm alt}(t)\le R_{\rm MTD}(t)$.

## Expansion

Because $\dot R=f_R(N,R)>0$, the resistant count is strictly increasing and can serve as a clock. Writing $\tilde N(r)$ and $\tilde S(r)$ for tumor sizes at the moment $R=r$, a treatment with pointwise larger $\tilde N(r)$ makes resistant cells grow more slowly (competition), so it reaches every resistant level later: comparison along $r$ replaces comparison along $t$. A lower dose keeps more sensitive cells, hence a larger tumor at each resistant level, hence slower resistance; this comparison principle on the resistant-size axis is what removes the earlier assumption that sensitive growth be non-increasing in $R$. Containment keeps the tumor as large as tolerable for as long as possible, maximizing competitive suppression of resistant cells.

## Sources

- Frank Alvarez, Yannick Viossat, "Tumor containment for Norton-Simon models", arXiv:2211.17041: Propositions 2 (MTD maximizes resistance) and 3 (containment minimizes resistance), and inequality (eq:bonus) in the proof of Proposition 3. <https://doi.org/10.48550/arXiv.2211.17041> Published version: Journal of Mathematical Biology 88 (2024) 41, <https://doi.org/10.1007/s00285-024-02062-3>.
