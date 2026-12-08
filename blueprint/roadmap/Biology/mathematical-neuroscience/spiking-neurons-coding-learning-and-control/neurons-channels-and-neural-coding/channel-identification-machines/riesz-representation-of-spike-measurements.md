# Riesz representation of spike measurements

This page concerns a linear filter in cascade with an ideal integrate-and-fire neuron, driven by a known trigonometric-polynomial input. It asks how each measurement that the neuron gives at a spike time can be read as a measurement of the projection of the filter itself.

Let $\mathcal H$ be the space of trigonometric polynomials of bandwidth $\Omega$ and order $L$ on $[0, T]$, $T = 2\pi L/\Omega$,

$$u(t) = \sum_{l=-L}^{L} u_l\, e_l(t), \qquad e_l(t) = \frac{1}{\sqrt T}\exp\!\Big(\frac{j l \Omega t}{L}\Big),$$

where $j$ is the imaginary unit and $u_l \in \mathbb C$ is the coefficient of $u$ on the basis element $e_l$, $l = -L, \dots, L$. The inner product is $\langle u, w\rangle = \int_0^T u(t)\overline{w(t)}\,dt$, where $\overline{z}$ is the complex conjugate of $z$; so $\overline{u_l}$ is the complex conjugate of the coefficient $u_l$ and $\overline{e_l(t)}$ that of $e_l(t)$. Each $u \in \mathcal H$ is also read as a $T$-periodic function on $\mathbb R$. The space $\mathcal H$ is a reproducing kernel Hilbert space with the Dirichlet kernel $K(s,t) = \sum_{l=-L}^{L} e_l(s)\overline{e_l(t)}$. A linear filter has impulse response $h \in L^1(\mathbb{R})$ supported in $[0, T]$, and its projection onto the input space is

$$(\mathcal P h)(t) = \int_0^T h(s)\,\overline{K(s,t)}\,ds .$$

For $u \in \mathcal H$ and a function $w$ on $[0, T]$, the convolution is $(u * w)(t) = \int_0^T w(s)\,u(t-s)\,ds$, with $u$ read as $T$-periodic.

In a [Filter]-[Ideal IAF] circuit, the filter output $v = u * h$ drives an ideal integrate-and-fire neuron with bias $b > 0$, capacitance $C > 0$ and threshold $\delta > 0$, producing spike times $t_1 < \dots < t_n$ in $[0, T]$ with the t-transform

$$\int_{t_k}^{t_{k+1}} (u * h)(s)\,ds = q_k, \qquad q_k = C\delta - b\,(t_{k+1} - t_k), \quad k = 1, \dots, n-1 .$$

**Lemma.** Let $u = \sum_{l=-L}^{L} u_l e_l \in \mathcal H$ be the known input of the circuit, with spike times $t_1 < \dots < t_n$ and measurements $q_k$, $k = 1, \dots, n-1$. Then each measurement is an inner product with the filter projection: $q_k = \langle \mathcal P h, \phi_k\rangle$ for $\phi_k = \sum_l \phi_{l,k} e_l \in \mathcal H$ with $\phi_{l,k} = \sqrt T \int_{t_k}^{t_{k+1}} \overline{u_l}\, \overline{e_l(t)}\,dt$, for $l = -L, \dots, L$.

## Expansion

The measurement functional $w \mapsto \int_{t_k}^{t_{k+1}} (u * w)$, for $w \in \mathcal H$, is bounded on $\mathcal H$, so the Riesz representation theorem gives $\phi_k$, and evaluating it on the basis $e_l$ gives the coefficients. This is Lemma 8 of the source.

## Sources

- A. A. Lazar, Y. B. Slutskiy, Channel identification machines, Comput. Intell. Neurosci. 2012 (2012), 209590, Lemma 8 (Section 3.2). <https://doi.org/10.1155/2012/209590> (PMCID: PMC3505648)
