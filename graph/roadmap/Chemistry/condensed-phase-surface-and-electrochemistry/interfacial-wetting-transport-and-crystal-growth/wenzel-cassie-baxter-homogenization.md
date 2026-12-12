# Wenzel and Cassie–Baxter Laws for Rough and Composite Surfaces

For drops much larger than the texture scale, homogenizing the capillary energy replaces Young's law by an effective one: $\cos\theta^*=r\cos\theta_Y$ on a rough surface wetted throughout (Wenzel) and $\cos\theta^*=f_1\cos\theta_1+f_2\cos\theta_2$ on a chemically patterned flat surface (Cassie–Baxter).

Fix $\gamma_{LV}>0$. Let $\varepsilon>0$ be the texture period and let the solid surface be the graph $\Sigma_\varepsilon=\{x_3=\varepsilon g(x'/\varepsilon)\}$ of a Lipschitz function $g$ that is $\mathbb{Z}^2$-periodic, with roughness ratio

$$
r=\int_{[0,1]^2}\sqrt{1+|\nabla g(y)|^2}\,dy\ \ge 1 .
$$

Let the adhesion coefficient $\sigma(y)=\gamma_{SL}(y)-\gamma_{SV}(y)$ be a $\mathbb{Z}^2$-periodic measurable function with $|\sigma(y)|\le\gamma_{LV}$, and define the local Young angle $\theta(y)\in[0,\pi]$ by $\gamma_{LV}\cos\theta(y)=-\sigma(y)$. Consider the energies $\mathcal{F}_\varepsilon(E)=\gamma_{LV}A_{LV}(E)+\int_{A_{SL}(E)}\sigma(x'/\varepsilon)\,d\mathcal{H}^2$ of liquid regions $E$ of fixed volume $v>0$ lying above $\Sigma_\varepsilon$ in a bounded container. As $\varepsilon\to 0$ the energies $\mathcal{F}_\varepsilon$ $\Gamma$-converge to a capillary energy on the flat plane $\{x_3=0\}$ with a constant effective adhesion coefficient $\sigma^*$, so limiting minimizers obey Young's law with apparent angle $\theta^*$ given by $\gamma_{LV}\cos\theta^*=-\sigma^*$. In particular:

(i) Cassie law. If $g\equiv 0$ (so $r=1$) and $\sigma$ takes the value $\sigma_k=-\gamma_{LV}\cos\theta_k$ on a periodic set of area fraction $f_k$, $k=1,2$, with $f_1+f_2=1$, then $\sigma^*=f_1\sigma_1+f_2\sigma_2$, that is

$$
\cos\theta^*=f_1\cos\theta_1+f_2\cos\theta_2 .
$$

(ii) Wenzel law. If $\sigma\equiv\sigma_Y=-\gamma_{LV}\cos\theta_Y$ is constant, the liquid fills the texture beneath its wetted region, and $|r\cos\theta_Y|\le 1$, then $\sigma^*=r\sigma_Y$, that is

$$
\cos\theta^*=r\cos\theta_Y ,
$$

so for $r>1$ roughness decreases $\theta^*$ when $\theta_Y<\pi/2$ and increases it when $\theta_Y>\pi/2$. (iii) Composite (Cassie–Baxter) state. If the liquid rests only on flat asperity tops of area fraction $f_1$ and spans trapped vapor on the complementary fraction $f_2=1-f_1$, the vapor patches act as a phase with $\theta_2=\pi$, giving $\cos\theta^*=f_1\cos\theta_Y-f_2$.

## Context

These laws explain superhydrophobicity and superhydrophilicity of textured surfaces and are the standard interpretation of apparent contact angles on real, rough or heterogeneous solids. The homogenization result places them on the same variational footing as Young's law.

## Depends on

- [Young–Dupré Contact-Angle Balance and Neumann Triangle](young-dupre-neumann-triangle.md)

## Proof depends on

- [Young–Dupré Contact-Angle Balance and Neumann Triangle](young-dupre-neumann-triangle.md)

## Expansion

The Cassie law follows because on a flat substrate the contact term is $\int_{A_{SL}}\sigma(x'/\varepsilon)$, and the weak-star convergence of $\sigma(x'/\varepsilon)$ to its cell mean, combined with strong $L^1$ convergence of the traces of wetted sets (compactness from the perimeter bound and the constraint $|\sigma|\le\gamma_{LV}$), gives the $\Gamma$-limit with $\sigma^*=\int\sigma$. For the Wenzel law one parametrizes $\Sigma_\varepsilon$ over the plane; when the liquid fills the texture the wetted-area density converges weakly to $r$, giving $\sigma^*=r\sigma_Y$, and the condition $|r\cos\theta_Y|\le1$ is exactly the condition that the limit problem is of partial-wetting type. The composite formula is the same averaging argument with vapor patches carrying adhesion coefficient $\gamma_{LV}$. Young's law for the limit functional, from the parent page, then converts $\sigma^*$ into $\theta^*$. Prerequisites are $\Gamma$-convergence for functionals on sets of finite perimeter, compactness of traces, weak convergence of periodic oscillating coefficients, and the cell problem that determines $\sigma^*$ when partial filling of the texture competes with full filling.

## Sources

- [R. N. Wenzel, Resistance of solid surfaces to wetting by water, Ind. Eng. Chem. 28 (1936) 988–994](https://doi.org/10.1021/ie50320a024)
- [A. B. D. Cassie, S. Baxter, Wettability of porous surfaces, Trans. Faraday Soc. 40 (1944) 546–551](https://doi.org/10.1039/TF9444000546)
- [G. Alberti, A. DeSimone, Wetting of rough surfaces: a homogenization approach, Proc. R. Soc. A 461 (2005) 79–97](https://doi.org/10.1098/rspa.2004.1364)
