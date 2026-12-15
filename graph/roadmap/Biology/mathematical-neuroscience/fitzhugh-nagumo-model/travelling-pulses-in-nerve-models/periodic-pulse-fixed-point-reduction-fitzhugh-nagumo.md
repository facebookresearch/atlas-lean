# Fixed-point reduction for periodic FitzHugh-Nagumo travelling pulses

Let $f(r) = r(r-a)(1-r)$, $0<a<1/2$, $\epsilon,\gamma,\ell>0$, $c>0$, and $\eta=\ell/(2\pi)$. For $\ell$-periodic profiles $\phi_1(y)=\varphi(y/\eta)$ and $\phi_2(y)=\psi(y/\eta)$, the travelling-wave equations become the $2\pi$-periodic system

$$
\eta^{-2}\varphi''+c\eta^{-1}\varphi'=\psi-f(\varphi),
\qquad
c\eta^{-1}\psi'=\epsilon(\gamma\psi-\varphi).
\tag{2.1}
$$

Write $\langle h\rangle=(2\pi)^{-1}\int_0^{2\pi}h(x)\,dx$, $\mathrm{I}_0h=h-\langle h\rangle$, $D=d/dx$, and let $D^{-1}h$ be the unique zero-average $2\pi$-periodic antiderivative of a zero-average continuous function $h$. Averaging (2.1) gives $\langle\psi\rangle=\langle f(\varphi)\rangle$, $\gamma\langle\psi\rangle=\langle\varphi\rangle$, and hence

$$
\langle\gamma f(\varphi)-\varphi\rangle=0.
\tag{2.2}
$$

For $\varphi_0=\mathrm{I}_0\varphi$ and $\psi_0=\mathrm{I}_0\psi$,

$$
\begin{aligned}
c\psi_0
&=\epsilon\eta D^{-1}(\gamma\psi-\varphi)\\
&=\epsilon\eta D^{-1}\bigl(\gamma[\psi-f(\varphi)]+[\gamma f(\varphi)-\varphi]\bigr)\\
&=\epsilon\gamma[\eta^{-1}\varphi'+c\varphi_0]
+\epsilon\eta D^{-1}[\gamma f(\varphi)-\varphi].
\end{aligned}
\tag{2.3}
$$

Suppose (2.2) uniquely determines $\varphi=\varphi_0+\langle\varphi\rangle$ from $\varphi_0$ in the neighborhood under consideration. Substitution gives

$$
\eta^{-2}\varphi''+c\eta^{-1}\varphi'
=\langle\psi\rangle+c^{-1}\epsilon\gamma\eta^{-1}\varphi'
+N_c(\varphi_0),
\tag{2.4}
$$

where

$$
N_c(\varphi_0)
=-f(\varphi)+\epsilon\gamma\varphi_0
+\epsilon c^{-1}\eta D^{-1}[\gamma f(\varphi)-\varphi].
\tag{2.5}
$$

Equivalently,

$$
\varphi''+\kappa\varphi'=\eta^2\mathrm{I}_0N_c(\varphi_0),
\qquad
\kappa=\eta(c-c^{-1}\epsilon\gamma).
\tag{2.6}
$$

On zero-average periodic functions,

$$
(D^2+\kappa D)^{-1}
=(D^2-\kappa^2\mathrm{I})^{-1}(\mathrm{I}-\kappa D^{-1}).
$$

Thus (2.1), with its mean determined by (2.2) and $\psi$ reconstructed from (2.3) and $\langle\psi\rangle=\langle f(\varphi)\rangle$, reduces to

$$
\varphi_0=\mathcal{N}_c(\varphi_0),
\qquad
\mathcal{N}_c(\varphi_0)
=\eta^2(D^2-\kappa^2\mathrm{I})^{-1}
(\mathrm{I}-\kappa D^{-1})\mathrm{I}_0N_c(\varphi_0).
\tag{2.7}
$$

For $\rho>0$, set $\mathcal{S}_\rho=\lbrace x\in\mathbb{C}:|\operatorname{Im}x|<\rho\rbrace$. Use the real Fourier expansion

$$
h(x)=\sum_{k=0}^{\infty}h_k\cos(kx)
+\sum_{k=1}^{\infty}h_{-k}\sin(kx).
\tag{2.8}
$$

Let $\mathcal{F}$ be the Banach space of $2\pi$-periodic real-analytic functions with this expansion, extending continuously to $\overline{\mathcal{S}_\rho}$ and having finite norm

$$
\Vert h\Vert=\sum_{k=-\infty}^{\infty}|h_k|\cosh(\rho k),
\qquad
\mathcal{F}_0=\mathrm{I}_0\mathcal{F}.
\tag{2.9}
$$

The operator $\mathcal{N}_c$ commutes with translations $\mathcal{T}_sh=h(\cdot-s)$. At a differentiable fixed point, differentiating $\mathcal{N}_c(\mathcal{T}_s\varphi_0)=\mathcal{T}_s\varphi_0$ yields

$$
D\mathcal{N}_c(\varphi_0)\varphi_0'=\varphi_0'.
\tag{2.10}
$$

Here $D\mathcal{N}_c$ denotes the derivative of the nonlinear operator. For the translation-invariant inner product $Q(g,h)=\sum_k g_kh_k$, one has $Q(g,g')=0$. Choose a Fourier polynomial $p_0\in\mathcal{F}_0$ and $p_1\in\mathcal{F}_0$ close to a multiple of $p_0'$, normalized by $Q(p_1,p_1)=1$, and define

$$
\mathbb{P}g=g-Q(g,p_1)p_1,
\qquad
\mathcal{N}'_c(g)=\mathbb{P}\mathcal{N}_c(g),
\quad g\in\mathcal{F}_0.
\tag{2.11}
$$

The scalar condition in the supplied form of Eq. (2.12) is

$$
Q(\mathcal{N}'_c(g_c),p_1)=0.
\tag{2.12}
$$

Let $A$ be a continuous linear operator on $\mathcal{F}_0$ approximating $[\mathrm{I}-D\mathcal{N}'_c(p_0)]^{-1}$, and define the quasi-Newton map

$$
\mathcal{M}_c(h)=h+\mathcal{N}'_c(p_0+Ah)-(p_0+Ah),
\qquad h\in\mathcal{F}_0.
\tag{2.13}
$$

For $g_c=p_0+Ah$, the equation $\mathcal{M}_c(h)=h$ is equivalent to $g_c=\mathcal{N}'_c(g_c)$. However, (2.11) implies $Q(\mathcal{N}'_c(g),p_1)=0$ for every $g$. Consequently, (2.12) adds no condition, and the asserted equivalence of $\mathcal{M}_c(h)=h$ together with (2.12) to $g_c=\mathcal{N}_c(g_c)$ does not follow from these definitions. For a projected fixed point, the precise algebraic equivalence is

$$
g_c=\mathcal{N}_c(g_c)
\quad\Longleftrightarrow\quad
Q(\mathcal{N}_c(g_c),p_1)=0,
$$

because $\mathcal{N}_c(g_c)-g_c=Q(\mathcal{N}_c(g_c),p_1)p_1$. This unprojected scalar differs from the one displayed in (2.12).

## Expansion

1. Verify invertibility of $D^2+\kappa D$ on $\mathcal{F}_0$ and the inverse formula used in (2.7).
2. Verify the mean elimination in (2.2), the reconstruction in (2.3), and the equivalence between (2.1) and (2.7).
3. Verify translation equivariance, differentiability, and the identity (2.10) on the relevant analytic domain.
4. Reconcile the scalar condition (2.12) with the projection (2.11) before deducing an unprojected fixed point from (2.13).

## Sources

- G. Arioli and H. Koch, Existence and stability of traveling pulse solutions of the FitzHugh–Nagumo equation, Nonlinear Anal. 113 (2015), 51–70, Section 2.1, Eqs. (2.1)–(2.13), PDF pp. 4–6. <https://doi.org/10.1016/j.na.2014.09.023>
