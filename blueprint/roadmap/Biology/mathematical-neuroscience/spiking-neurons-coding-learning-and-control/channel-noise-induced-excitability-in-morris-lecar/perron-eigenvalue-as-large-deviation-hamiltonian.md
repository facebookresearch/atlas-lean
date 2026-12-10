# Perron eigenvalue as large-deviation Hamiltonian

This page is about the stochastic hybrid Morris–Lecar neuron with sodium and potassium channel noise in the weak-noise limit. It asks which function is the Hamiltonian of the large deviation principle for its voltage and potassium paths, and how that Hamiltonian relates to the most probable paths.

**Model.** In the Morris–Lecar neuron with $N$ two-state sodium channels and $M$ two-state potassium channels, with $n$ and $m$ open,

$$
\frac{dv}{dt}=\frac nNf_{\mathrm{Na}}(v)+\frac mMf_{\mathrm K}(v)+f_{\mathrm L}(v)+I_{\mathrm{app}},
$$

and each channel opens and closes with voltage-dependent rates ($\beta_ia_i(v)$ closed$\to$open, $\beta_ib_i(v)$ open$\to$closed, $i=\mathrm{Na},\mathrm K$). So $(v,m,n)$ is a piecewise deterministic (stochastic hybrid) Markov process whose density solves a Chapman–Kolmogorov equation. Here $f_{\mathrm{Na}}(v)$, $f_{\mathrm K}(v)$ and $f_{\mathrm L}(v)$ are the sodium, potassium and leak current terms, and $I_{\mathrm{app}}$ is the applied current. The rates are $a_{\mathrm{Na}}(v)=e^{4(\gamma_{\mathrm{Na}}v+\kappa_{\mathrm{Na}})}$, $b_{\mathrm{Na}}=1$, $a_{\mathrm K}(v)=e^{\gamma_{\mathrm K}v+\kappa_{\mathrm K}}$ and $b_{\mathrm K}(v)=e^{-\gamma_{\mathrm K}v-\kappa_{\mathrm K}}$. With fast sodium gating $\beta_{\mathrm{Na}}^{-1}=\epsilon$ and many potassium channels $M^{-1}=\hat\gamma\epsilon$, where $\hat\gamma=O(1)$, the deterministic Morris–Lecar model is recovered as $\epsilon\to0$. Rare events are governed by a stationary density of WKB form

$$
p_s(n,\mathbf x)\sim\mathcal N\bigl[r_0(n\mid\mathbf x)+\epsilon r_1(n\mid\mathbf x)\bigr]k(\mathbf x)\,e^{-W(\mathbf x)/\epsilon},\qquad \mathbf x=(v,\ m/M),
$$

with normalization constant $\mathcal N$, pre-exponential factor $k$, and quasipotential $W$ solving the Hamilton–Jacobi equation $\mathcal H(\mathbf x,\nabla W)=0$. At leading order $r_0(\cdot\mid\mathbf x)$ is the positive null vector of the matrix $\mathbb M(\mathbf p)=A+D(\mathbf p)$, where $A$ is the generator of the sodium-channel birth–death chain and $D(\mathbf p)$ is diagonal (voltage drift times $p_v$ plus the potassium contribution).

**The matrix $\mathbb M(\mathbf p)$.** Write $\mathbf x=(v,w)$ with $w=m/M$, and let $\mathbf p=(p_v,p_w)$ be its conjugate momentum. $A$ acts on $n=0,\dots,N$. Its rate from $n$ to $n+1$ is $(N-n)a_{\mathrm{Na}}(v)$, its rate from $n$ to $n-1$ is $n$, and its diagonal entries make the column sums zero. $D(\mathbf p)$ has the diagonal entries $p_vF(\mathbf x,n)+h(\mathbf x,p_w)$, where $F(\mathbf x,n)=\frac nNf_{\mathrm{Na}}(v)+wf_{\mathrm K}(v)+f_{\mathrm L}(v)+I_{\mathrm{app}}$ and

$$
h(\mathbf x,p_w)=\frac{\beta_{\mathrm K}}{\hat\gamma}\sum_{j=\pm}\bigl(e^{-j\hat\gamma p_w}-1\bigr)\Omega^{j}_{\mathrm K}(Mw\mid v)/M,
$$

with $\Omega^{+}_{\mathrm K}(m\mid v)=(M-m)a_{\mathrm K}(v)$ and $\Omega^{-}_{\mathrm K}(m\mid v)=mb_{\mathrm K}(v)$. The Perron eigenvalue $\mathcal H(\mathbf x,\mathbf p)$ of $\mathbb M(\mathbf p)$ is its real, simple eigenvalue with a positive eigenvector, which exceeds the real part of every other eigenvalue ([Perron eigenvalue of A+D(p)](perron-eigenvalue-of-a-d-p.md)).

**Large deviation principle.** As $\epsilon\to0$, the distribution of a path $\mathbf x(t)$ is approximated by $\mathcal P[\mathbf x(t)]\asymp\exp\{-\epsilon^{-1}\int_{t_0}^{t}L[\mathbf x(s),\mathbf x'(s)]\,ds\}$. The Lagrangian $L$ is the Legendre transform $L[\mathbf x,\mathbf x']=\sup_{\mathbf p\in\mathbb R^2}\{\mathbf p\cdot\mathbf x'-\mathcal H(\mathbf x,\mathbf p)\}$ of a Hamiltonian, and that Hamiltonian is the Hamiltonian of the large deviation principle. A most probable path from $\mathbf x_0$ to $\mathbf x$ minimises $\int L\,ds$ over the continuous paths with these end points. Characteristics are the solutions $(\mathbf x(t),\mathbf p(t))$ of Hamilton's equations of that Hamiltonian.

**Proposition.** Let $\mathcal H(\mathbf x,\mathbf p)$ be the Perron eigenvalue of $\mathbb M(\mathbf p)=A+D(\mathbf p)$. $\mathcal H$ is the Hamiltonian of the large deviation principle, whose characteristics $\dot{\mathbf x}=\nabla_{\mathbf p}\mathcal H$, $\dot{\mathbf p}=-\nabla_{\mathbf x}\mathcal H$ on $\mathcal H=0$ are the most probable paths.

The source obtains this formally, from large deviations from an averaged system. It assumes that its limit formula for $\mathcal H$ implies a large deviation principle, and it does not prove this step.

## Sources

- J. M. Newby, "Spontaneous excitability in the Morris–Lecar model with ion channel noise", arXiv:1406.2914 (2014), Section 3 (WKB approximation) and appendix "Large deviation principle", <https://doi.org/10.48550/arXiv.1406.2914>.
- Published version: J. M. Newby, "Spontaneous Excitability in the Morris–Lecar Model with Ion Channel Noise", SIAM Journal on Applied Dynamical Systems 13 (2014), 1756–1791, <https://doi.org/10.1137/140971385>.
