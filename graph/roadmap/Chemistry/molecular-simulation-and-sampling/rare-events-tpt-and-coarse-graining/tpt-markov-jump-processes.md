# Transition Path Theory for Markov Jump Processes

For an irreducible continuous-time Markov chain on a finite state space, the reactive flux between two states is $f_{ij}=\pi_iq^-_iL_{ij}q^+_j$, its net part is conserved off the source and target sets, and the reaction rate is the total reactive flux out of the source set.

Let $S$ be a finite set and $L=(L_{ij})_{i,j\in S}$ an irreducible generator: $L_{ij}\ge 0$ for $i\ne j$ and $\sum_jL_{ij}=0$. Let $\pi$ be its unique stationary distribution, so $\pi_i>0$, $\sum_i\pi_i=1$ and $\pi L=0$, and let $\tilde L_{ij}=\pi_jL_{ji}/\pi_i$ be the generator of the time-reversed chain. Let $A,B\subset S$ be nonempty and disjoint. The forward committor $q^+$ and backward committor $q^-$ are the unique solutions of

$$
\sum_{j\in S}L_{ij}q^+_j=0,\quad \sum_{j\in S}\tilde L_{ij}q^-_j=0\quad (i\notin A\cup B),\qquad q^+|_A=0,\ q^+|_B=1,\ q^-|_A=1,\ q^-|_B=0 .
$$

For $i\ne j$ set $f_{ij}=\pi_iq^-_iL_{ij}q^+_j$, set $f_{ii}=0$, and let $f^+_{ij}=\max(f_{ij}-f_{ji},0)$ be the effective flux. Then:

(i) For every $i\notin A\cup B$, $\sum_{j}(f_{ij}-f_{ji})=0$ and $\sum_j(f^+_{ij}-f^+_{ji})=0$.

(ii) The rate $k_{AB}:=\sum_{i\in A,j\in S}f_{ij}$ satisfies $k_{AB}=\sum_{i\in A,j\in S}f^+_{ij}=\sum_{i\in S,j\in B}f_{ij}>0$.

(iii) Almost surely, $f_{ij}$ is the long-time average number per unit time of jumps $i\to j$ made by reactive pieces of the trajectory (from the last exit from $A$ to the next entrance into $B$), and $k_{AB}$ is the long-time average number of completed reactive pieces per unit time.

(iv) Call a sequence $w=(i_0,\dots,i_n)$ of distinct states with $i_0\in A$, $i_n\in B$ and $i_1,\dots,i_{n-1}\notin A\cup B$ a reaction pathway, with capacity $c(w)=\min_{0\le k<n}f^+_{i_ki_{k+1}}$. A pathway $w^\star$ of maximal capacity exists and $c(w^\star)>0$; moreover $f^+-c(w^\star)\mathbf 1_{w^\star}$, where $\mathbf 1_{w^\star}$ is the indicator of the edges of $w^\star$, is again nonnegative, conserved off $A\cup B$, and has total outflow $k_{AB}-c(w^\star)$ from $A$. Iterating this step gives the bottleneck decomposition into dominant reaction pathways.

## Context

The discrete version of transition path theory is the standard tool for analysing reactive pathways in Markov state models of conformational change and in chemical reaction networks. It turns the network of transition rates into a conserved flux network whose dominant channels are the reaction mechanisms.

## Depends on

None.

## Proof depends on

None.

## Expansion

Uniqueness of the committors follows from irreducibility: the difference of two solutions is harmonic off $A\cup B$ and vanishes on $A\cup B$, so it vanishes by the discrete maximum principle. Conservation in (i) is the computation $\sum_jf_{ij}=-\pi_iq^-_iL_{ii}q^+_i=\sum_jf_{ji}$, using $Lq^+=0$, $\tilde Lq^-=0$ and $\tilde L_{ii}=L_{ii}$ at $i\notin A\cup B$. For (ii), $f_{ji}=0$ when $i\in A$ (because $q^+_i=0$) and $f_{ij}=0$ when $i\in B$ (because $q^-_i=0$); summing the conservation law over $S\setminus(A\cup B)$ identifies outflow from $A$ with inflow into $B$, and positivity follows by following a path from $A$ to $B$ after its last visit to $A$. Part (iii) uses the ergodic theorem with the strong Markov property and time reversal, and (iv) uses finiteness of the set of pathways and flow decomposition of a conserved nonnegative flow into source-to-sink paths and cycles. Prerequisites: ergodic theorem for finite continuous-time chains, time reversal of stationary chains, and the flow decomposition theorem.

## Sources

- P. Metzner, C. Schutte, E. Vanden-Eijnden, Transition path theory for Markov jump processes, Multiscale Model. Simul. 7 (2009) 1192-1219. [doi:10.1137/070699500](https://doi.org/10.1137/070699500)
