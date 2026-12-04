# Decay-rate certificate for the network SIS model

**Setting.** Locations $i=1,\dots,n$ have infected fractions $x_i(t)\in[0,1]$ evolving by the network SIS model

$$\dot x_i=(1-x_i)\sum_{j=1}^n\beta a_{ij}x_j-\gamma x_i,\qquad\text{i.e.}\quad \dot x=\mathrm{diag}(\mathbf{1}-x)\,\beta Ax-\gamma x,$$

with transmission rate $\beta$, recovery rate $\gamma$ and a nonnegative mixing matrix $A=(a_{ij})$. When residents of location $i$ (population $N_i$) spend fraction $\tau_{il}$ of their time at location $l$, infection is acquired in proportion to prevalence among those present, which gives

$$a_{ij}=\sum_{l=1}^n\tau_{il}\tau_{jl}\frac{N_j}{\sum_kN_k\tau_{kl}},\qquad A=C B^\top,\ C=\tau,\ B^\top=D_1\tau^\top D_2,$$

with $D_1=\mathrm{diag}\big(\sum_kN_k\tau_{kl}\big)^{-1}$ and $D_2=\mathrm{diag}(N_1,\dots,N_n)$. For a matrix $P$ with nonnegative off-diagonal entries, $\lambda_{\max}(P)$ denotes its Perron–Frobenius eigenvalue.

**Theorem.** Let $A$ be strongly connected (irreducible) and $\alpha\ge0$.

1. If $\lambda_{\max}(\beta A-\gamma I)\le-\alpha$, then there is a positive linear combination $\sum_iv_ix_i(t)$ (with $v$ the left Perron eigenvector) that decays to zero at rate $\alpha$ from every initial condition and every starting time.
2. Conversely, if $\lambda_{\max}(\beta A-\gamma I)>-\alpha$, there is an initial condition $x(0)>0$ from which no positive linear combination of the $x_i(t)$ decays at rate $\alpha$.

**Remark (COVID-19 network model).** The source also treats the two-class model (its (2.1)–(2.2); (4.5) in the supplement)

$$\dot s_i=-s_i\sum_ja_{ij}(\beta_ax^a_j+\beta_sx^s_j),\qquad \dot x^a_i=s_i\sum_ja_{ij}(\beta_ax^a_j+\beta_sx^s_j)-(\varepsilon+r_a)x^a_i,\qquad \dot x^s_i=\varepsilon x^a_i-r_sx^s_i,$$

with susceptible fractions $s_i$, asymptomatic and symptomatic infected fractions $x^a_i$, $x^s_i$, transmission rates $\beta_a,\beta_s$, recovery rates $r_a,r_s$ and symptom-onset rate $\varepsilon$. Let

$$M(t_0)=\begin{pmatrix}\beta_a\,\mathrm{diag}(s(t_0))A-(\varepsilon+r_a)I & \beta_s\,\mathrm{diag}(s(t_0))A\\ \varepsilon I & -r_sI\end{pmatrix}.$$

If $A$ is strongly connected, $\beta_a,\beta_s,\varepsilon\ge0$, $s(t_0)>0$, $M(t_0)$ is strongly connected and $\lambda_{\max}(M(t_0))\le-\alpha$, then some positive linear combination of the $x^a_i(t)$, $x^s_i(t)$ decays at rate $\alpha$ from time $t_0$ (the source's Proposition 4.2, using that $s$ is non-increasing). Only this sufficient direction is proved; no converse is claimed.

So, although the dynamics is nonlinear, a guaranteed exponential decay rate of the epidemic reduces to a linear eigenvalue bound.

## Remarks

The source states its Proposition 4.2 as "Suppose the matrix $A$ is strongly connected, and $s(t_0)>0$. If $\lambda_{\max}(M(t_0))\le-\alpha$, then there exists a positive linear combination of the quantities $x^a_i(t), x^s_i(t)$ which decays at rate $\alpha$ starting at time $t_0$" (Supplementary Information, Section 4.3), with no condition on the rates, whose model gives the SIR model at $\beta_s=\varepsilon=r_s=0$ (Section 2); this fails, see the Expansion. Its proof applies its Lemma 4.3, stated for "a strongly connected matrix whose off-diagonal elements are nonnegative", to $M(t_0)$ (Section 4.3); the source leaves implicit that $M(t_0)$ must be such a matrix.

## Expansion

Let $v>0$ be the left Perron eigenvector of $\beta A-\gamma I$, with eigenvalue $\lambda=\lambda_{\max}$. Since $1-x_i\le1$ and the off-diagonal entries are nonnegative, $\frac{d}{dt}v^\top x=\beta v^\top\mathrm{diag}(\mathbf 1-x)Ax-\gamma v^\top x\le v^\top(\beta A-\gamma I)x=\lambda v^\top x$, so $v^\top x(t)\le e^{\lambda(t-t_0)}v^\top x(t_0)$, which gives part 1. For the converse, near $x=0$ the dynamics is close to the linear system $\dot x=(\beta A-\gamma I)x$; starting along the right Perron eigenvector, every positive combination decays no faster than $e^{\lambda t}$ up to lower-order terms, which is slower than $e^{-\alpha t}$.

Derived here, not stated in the source: when $s(t_0)>0$ and $\beta_a,\beta_s,\varepsilon\ge0$, the matrix $M(t_0)$ is strongly connected exactly when $\beta_s>0$, $\varepsilon>0$ and $A$ is strongly connected with a positive entry in every column, the last condition being automatic when $n\ge2$: the entries $\beta_s s_i(t_0)a_{ij}$ and $\varepsilon$ lead from the asymptomatic class at $i$ to the symptomatic class at $j$ and back to the asymptomatic class at $j$, and no other entries reach a symptomatic class. Without these conditions the conclusion can fail. Take $n=1$, $A=(1)$, $\beta_a=1$, $\beta_s=0$, $\varepsilon=1$, $r_a=\tfrac12$, $r_s=2$, $\alpha=1$ and, at $t_0$, $s=\tfrac12$, $x^a=\tfrac14$, $x^s=0$. Then $M(t_0)=\begin{pmatrix}-1&0\\1&-2\end{pmatrix}$ has $\lambda_{\max}=-1=-\alpha$, while $\dot x^a=-\tfrac14$ and $\dot x^s=\tfrac14$ at $t_0$, so for all $v_1,v_2>0$ the function $e^{\alpha(t-t_0)}(v_1x^a+v_2x^s)$ has derivative $v_2/4>0$ at $t_0$, and no positive linear combination decays at rate $\alpha$. More generally the conclusion fails whenever $\beta_s=0$, $\varepsilon>0$ and $\lambda_{\max}(M(t_0))=-\alpha$ is the Perron root of the asymptomatic block $\beta_a\,\mathrm{diag}(s(t_0))A-(\varepsilon+r_a)I$, starting from $x^a(t_0)$ a small positive Perron vector of that block and $x^s(t_0)=0$; and with $n=1$ and $A=(0)$, whose one-node graph is strongly connected under the convention that a single vertex is, $M(t_0)$ is lower triangular for every $\beta_s$, and the conclusion fails when $\varepsilon>0$ and $-(\varepsilon+r_a)=-\alpha\ge-r_s$.

## Sources

- Qianqian Ma, Yang-Yu Liu, Alex Olshevsky, "Optimal Lockdown for Pandemic Control", arXiv:2010.12923v4 (2022): main text Section 2 (the model (2.1)–(2.2) and its SIR and SEIR cases); Supplementary sections "Network SIS Model", "Construction of The Matrix $A$" and "Stability of The Network SIS and COVID-19 Models" (Section 3, decay at a rate; Section 4.3, Propositions 4.1 and 4.2, Lemma 4.3 and the proof of Proposition 4.2). <https://doi.org/10.48550/arXiv.2010.12923> Published version: IEEE Transactions on Automatic Control 69 (2024) 4538–4553, <https://doi.org/10.1109/tac.2023.3340556>.
