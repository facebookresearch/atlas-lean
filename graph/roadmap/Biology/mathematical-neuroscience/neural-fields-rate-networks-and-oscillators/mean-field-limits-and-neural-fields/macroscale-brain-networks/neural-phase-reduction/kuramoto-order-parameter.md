# Kuramoto order parameter (complex phase centroid)

**Definition (Breakspear, Heitmann, and Daffertshofer, §2.2, p. 2, Eq. (4), and its discussion on p. 3).** Let $N$ be a positive integer, let $I \subseteq \mathbb{R}$ be a time interval, and let $\theta_m : I \to \mathbb{R}$ be the phase in radians of oscillator $m$, for $m=1,\ldots,N$. For each $t \in I$, define the complex phase centroid by

$$
Z(t)=\frac{1}{N}\sum_{m=1}^{N} e^{i\theta_m(t)},
$$

where $i$ is the imaginary unit. The Kuramoto order parameter is the modulus $r(t)=|Z(t)|$, with $r(t)\in[0,1]$. In the polar expression $Z(t)=r(t)e^{i\psi(t)}$, choose $\psi(t)\in\mathbb{R}$ to be an argument of $Z(t)$ when $r(t)>0$. When $r(t)=0$, any real value of $\psi(t)$ gives the same centroid.

## Sources

- M. Breakspear, S. Heitmann, and A. Daffertshofer, "Generative models of cortical oscillations: neurobiological implications of the Kuramoto model," *Frontiers in Human Neuroscience* 4 (2010), 190, §2.2, p. 2, Eq. (4), and its discussion on p. 3. <https://doi.org/10.3389/fnhum.2010.00190>
