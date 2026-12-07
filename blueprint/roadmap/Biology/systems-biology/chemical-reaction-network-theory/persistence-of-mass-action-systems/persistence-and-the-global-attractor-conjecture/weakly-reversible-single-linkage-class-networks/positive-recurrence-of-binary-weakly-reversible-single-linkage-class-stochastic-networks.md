# Positive recurrence of binary weakly reversible single-linkage-class stochastic networks

**Setting.** A stochastic mass action system $(\mathscr{S},\mathscr{C},\mathscr{R},\kappa)$ is the continuous-time Markov chain $X$ on $\mathbb{Z}^N_{\ge0}$ that jumps by $y'-y$ at rate $\kappa_{y\to y'}\prod_i\frac{x_i!}{(x_i-y_i)!}\mathbf{1}_{x\ge y}$. The network is *binary* if every complex has total molecularity at most $2$ ($\|y\|_1\le2$). Weak reversibility and a single linkage class are as in the deterministic theory, which guarantees bounded and persistent deterministic trajectories.

**Statements.**

1. *(Main theorem.)* If $(\mathscr{S},\mathscr{C},\mathscr{R},\kappa)$ is weakly reversible, binary and has a single linkage class, and for every species $S$ at least one of $S$, $2S$ is a complex, then $X$ is positive recurrent on each closed communicating class.
2. *(Tier criterion.)* For a sequence $\{z_n\}$ in $\mathbb Z^N_{\ge0}$, write $\lambda_y(x) = \prod_i \frac{x_i!}{(x_i - y_i)!}\mathbf 1_{x \ge y}$. The complexes have a *D-type partition* $T^{D,1}_{\{z_n\}}, \dots, T^{D,P}_{\{z_n\}}$ along $\{z_n\}$ if $\lim_n (z_n \vee 1)^y/(z_n \vee 1)^{y'} \in (0,\infty)$ exists for $y, y'$ in the same tier and $\lim_n (z_n \vee 1)^{y'}/(z_n \vee 1)^{y} = 0$ for $y \in T^{D,i}$, $y' \in T^{D,k}$, $i < k$; an *S-type partition* $T^{S,1}_{\{z_n\}}, \dots, T^{S,P'}_{\{z_n\}}, T^{S,\infty}_{\{z_n\}}$ is defined in the same way from the intensities $\lambda_y(z_n)$, with $T^{S,\infty}_{\{z_n\}}$ the complexes for which $\lambda_y(z_n) = 0$ for all $n$ and $\lambda_y(z_n) \ne 0$ for all $n$ for the others. The sequence is a *proper tier sequence* of $X$ if every $z_n$ lies in the state space of $X$, each coordinate $z_{n,i}$ converges in $[0,\infty]$ with at least one limit $\infty$, and both partitions exist. A weakly reversible single-linkage-class stochastic mass action system is positive recurrent if $T^{S,1}_{\{z_n\}}\subset T^{D,1}_{\{z_n\}}$ for every proper tier sequence $\{z_n\}$ of $X$.
3. *(Embedded chains.)* If the total jump intensity $\bar\lambda$ is bounded below on a closed class and the embedded discrete-time chain restricted to it is positive recurrent, then $X$ is non-explosive and positive recurrent there.

## Depends on

- [Boundedness for single linkage class networks](boundedness-for-single-linkage-class-networks.md)
- [Uniform persistence gives permanence](uniform-persistence-gives-permanence.md)
- [Tier lemma for partially monotonic sequences](tier-lemma-for-partially-monotonic-sequences.md)
- [Weakly reversible reaction network](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/is-weakly-reversible.md)

## Proof depends on

- [Foster's criterion for positive recurrence](../../../../../../Probability/markov-chains/foster-lyapunov-criteria/foster-s-criterion-for-positive-recurrence.md)

## Expansion

The deterministic boundedness proof finds, along any escaping sequence, a conservation-type function that the dominant reactions decrease. In the stochastic setting this function serves as a Lyapunov function, but one step of the jump chain only sees a single reaction, so the argument studies the $n$-step embedded chain, over which the dominant top-tier reactions have fired with high probability and produce a uniform negative drift outside a finite set (Foster's criterion). Falling factorials can differ from monomials when some counts are small, which is where the tier inclusion is needed; for binary networks with each species appearing as $S$ or $2S$, the inclusion holds, giving the main theorem.

## Sources

- David F. Anderson, Daniele Cappelletti and Jinsu Kim, "Stochastically modeled weakly reversible reaction networks with a single linkage class", Journal of Applied Probability 57 (2020), 792–810, <https://doi.org/10.1017/jpr.2020.28>; numbering as in arXiv:1904.08967: Theorems 3.1, 4.1 and 6.1.
