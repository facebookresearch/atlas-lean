# Ideal containment and ideal MTD bound outcomes

This page concerns a tumor made of treatment-sensitive and fully resistant cells. It compares idealized containment and idealized maximal-tolerated-dose treatments, which may remove sensitive cells arbitrarily fast, with an arbitrary treatment. The comparison covers time to treatment failure, resistant population, tumor size and survival time.

**Model.** A tumor consists of treatment-sensitive cells $S$ and fully resistant cells $R$, with total size $N=S+R$, under a treatment level $L(t)\in[0,L_{\max}]$ that is strongly piecewise $C^1$ (there are times $0=t_0<t_1<\dots<t_m$ such that on each $[t_k,t_{k+1})$ and on $[t_m,\infty)$, $L$ coincides with a $C^1$ function defined on a neighbourhood of that interval):

$$\frac{dN}{dt}=f_N(N,R,L),\qquad \frac{dR}{dt}=f_R(N,R),$$

where, on $R_0\le R\le N\le N_{\rm crit}$, $f_N$ is non-increasing in $L$ and positive when $L=0$ (untreated tumors grow), and $f_R$ is positive and non-increasing in $N$ (resistant cells always grow, but more slowly in larger tumors: competition); moreover $f_N$ and $f_R$ are $C^1$ on a neighbourhood of $\{R_0\le R\le N\le N_{\rm crit},\ 0\le L\le L_{\max}\}$, and $R(t)<N(t)$ for all $t$. No monotonicity of the sensitive growth rate in $R$ is assumed, so Norton–Simon chemotherapy models and mutations from sensitive to resistant cells are included. Here $L_{\max}$ is the treatment level of the maximal tolerated dose. Treatment fails when $N$ exceeds a tolerable size $N_{\rm tol}\ge N_0$; the patient dies at $N_{\rm crit}\ge N_{\rm tol}$, and the survival time is the time at which $N$ becomes larger than $N_{\rm crit}$.

Treatments: an arbitrary *alternative* treatment (alt) with $L=L_{\max}$ whenever $N>N_{\rm tol}$, and the idealized versions, which may remove sensitive cells arbitrarily fast. *Ideal MTD* (idMTD) removes all sensitive cells at once. *Ideal containment* (idCont) lets the tumor grow to $N_{\rm tol}$ and holds $N=N_{\rm tol}$ while sensitive cells remain. For a treatment $X$, $t_X$ is its time to treatment failure (the first time $N$ exceeds $N_{\rm tol}$; under the idealized treatments, the time $R$ reaches $N_{\rm tol}$). $R_X(t)$, $N_X(t)$ and $S_X(t)$ are its resistant population, tumor size and sensitive population at time $t$. All compared treatments start from the same initial condition $(R(0),N(0))=(R_0,N_0)$. The alternative treatment eliminates the sensitive cells before failing when $S_{\rm alt}(t_{\rm alt})=0$.

**Proposition.** $t_{\rm alt}\le t_{\rm idCont}$ for every alternative treatment. If the alternative treatment eliminates the sensitive cells before failing, then $t_{\rm alt}\ge t_{\rm idMTD}$, $R_{\rm idCont}\le R_{\rm alt}\le R_{\rm idMTD}$ at all times and $N_{\rm idCont}\le N_{\rm alt}\le N_{\rm idMTD}$ after $t_{\rm alt}$: ideal containment maximizes and ideal MTD minimizes time to treatment failure and survival time.

## Expansion

Containment keeps the tumor as large as tolerable for as long as possible, maximizing competitive suppression of resistant cells.

## Sources

- Frank Alvarez, Yannick Viossat, "Tumor containment for Norton-Simon models", arXiv:2211.17041: Proposition 5 (comparison with ideal MTD and ideal containment). <https://doi.org/10.48550/arXiv.2211.17041> Published version: Journal of Mathematical Biology 88 (2024) 41, <https://doi.org/10.1007/s00285-024-02062-3>.
