# Gaussian limit of Knudsen–Hein motif counts

This page is about the Knudsen–Hein stochastic context-free grammar for RNA secondary structures. Take a random structure with $n$ nucleotides and count its base pairs, its helices or its loops of a fixed type. The page asks how this count is distributed for large $n$, and how fast its standardized law approaches a limit.

**Model.** The Knudsen–Hein stochastic context-free grammar (used by the Pfold RNA structure predictor) generates secondary structures by the rules

$$S\to LS\ (p_1)\mid L\ (q_1),\qquad L\to dFd'\ (p_2)\mid s\ (q_2),\qquad F\to dFd'\ (p_3)\mid LS\ (q_3),$$

with $p_i+q_i=1$ and $p_i,q_i>0$ for $i=1,2,3$. Here $s$ is an unpaired base and $d\,d'$ a base pair. The probability of a structure derived from $S$ is the product of the probabilities of the rules used. A random structure with $n$ nucleotides is drawn with these probabilities from the structures with $n$ nucleotides. The probability generating functions in the number $n$ of nucleotides satisfy $S=p_1LS+q_1L$, $L=p_2z^2F+q_2z$ and $F=p_3z^2F+q_3LS$, so

$$p_2q_3z^2S(z)^2-(1-p_1q_2z)(1-p_3z^2)S(z)+q_1q_2z(1-p_3z^2)=0 .$$

The grammar is consistent ($S(1)=1$) iff $(1+q_1)q_2\ge1$. The dominant singularity of $S$ is a square-root branch point $\rho_0$. It is the smallest positive root of $R(z)=(1-p_1q_2z)^2(1-p_3z^2)-4p_2q_1q_2q_3z^3$, with $1\le\rho_0<\min\{1/(p_1q_2),1/\sqrt{p_3}\}$. Since $R(1)=q_3(p_2-q_1q_2)^2$, $\rho_0>1$ except on the boundary $(1+q_1)q_2=1$ of the consistent region, where $\rho_0=1$.

**Motifs.** A helix is a set of contiguous nested base pairs. A hairpin is a run of consecutive unpaired bases closed by one base pair. A bulge interrupts a helix with unpaired bases on one strand only. It is a left or a right bulge, by the side on which those bases are. An interior loop separates two helices with unpaired bases on both strands. A multiloop has three or more helices radiating from it.

**Nondegeneracy function.** Take a motif type $\star$: base pairs, helices, hairpins, left bulges, interior loops or multiloops. Let $u$ mark the number of motifs $\star$, so that the generating function has the form $S^\star(z,u)=Q^\star(z,u)+B^\star(z,u)\sqrt{C^\star(z,u)}$ with a polynomial $C^\star$. For base pairs, $C^{bp}(z,u)=(1-p_1q_2z)^2(1-p_3z^2u)^2-4p_2q_1q_2q_3z^3u(1-p_3z^2u)$. Write $C_{i,j}=\partial^{i+j}C^\star/\partial z^i\partial u^j$. Let $V^\star=\rho_0C_{1,0}^2C_{0,2}-2\rho_0C_{1,0}C_{1,1}C_{0,1}+\rho_0C_{2,0}C_{0,1}^2+C_{0,1}^2C_{1,0}+\rho_0C_{0,1}C_{1,0}^2$, evaluated at $z=\rho_0$ and $u=1$. Then $f(p_1,p_2,p_3)=V^{bp}V^{hel}V^{hp}V^{lb}V^{i}V^{m}$, with $\rho_0$ taken as a function of $(p_1,p_2,p_3)$. Finally, $\Phi(x)=\frac{1}{\sqrt{2\pi}}\int_{-\infty}^{x}e^{-c^2/2}\,dc$ is the standard normal distribution function.

**Theorem.** Let $\mathbb X_n$ count, in a random structure with $n$ nucleotides drawn from the grammar, the base pairs, the helices, or the loops of a fixed type (hairpin, bulge, interior, multiloop). For all probability parameters outside a measure-zero set, given by a nondegeneracy condition $f(p_1,p_2,p_3)\ne0$, there are constants $\mu,\sigma>0$ with
$$\sup_{x\in\mathbb R}\Big|\mathbb P\Big(\frac{\mathbb X_n-\mu n}{\sqrt{\sigma^2n}}<x\Big)-\Phi(x)\Big|=O(n^{-1/2}).$$

## Expansion

Marking a motif by a variable $u$ turns the grammar equations into an algebraic system for $S(z,u)$, and the dominant singularity $\rho(u)$ moves analytically with $u$ near $u=1$. The quasi-powers theorem (Hwang; Flajolet–Sedgewick) then gives a Gaussian limit with mean $\mu n$, $\mu=-\rho'(1)/\rho(1)$, and linear variance, provided the variability condition $\sigma^2\ne0$ holds. That condition is the polynomial $f$, which vanishes only on a null set.

## Sources

- Svetlana Poznanovik, Christine E. Heitsch, "Asymptotic distribution of motifs in a stochastic context-free grammar model of RNA folding", arXiv:1204.3670 (2012), Theorem 2.2, <https://doi.org/10.48550/arXiv.1204.3670>.
