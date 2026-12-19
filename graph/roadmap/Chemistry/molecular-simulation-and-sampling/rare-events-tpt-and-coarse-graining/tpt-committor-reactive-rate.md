# Transition Path Theory: Committor Equation, Reactive Current and Rate

For overdamped Langevin dynamics in a confining potential, the forward committor between two disjoint compact sets solves a Dirichlet problem for the generator, the reactive current is $J_{AB}=\beta^{-1}\rho\nabla q_+$, it is divergence-free off the two sets, and its flux through every dividing surface equals the reaction rate.

Let $d\ge 1$, $\beta>0$ and $V\in C^\infty(\mathbb R^d)$ with $V(x)\to\infty$ and $\tfrac12|\nabla V(x)|^2-\beta^{-1}\Delta V(x)\to\infty$ as $|x|\to\infty$, so that $Z=\int_{\mathbb R^d}e^{-\beta V}dx<\infty$. Put $\rho=Z^{-1}e^{-\beta V}$ and consider

$$
dX_t=-\nabla V(X_t)dt+\sqrt{2\beta^{-1}}dW_t,\qquad L=-\nabla V\cdot\nabla+\beta^{-1}\Delta ,
$$

which is ergodic and reversible with respect to $\rho$. Let $A,B\subset\mathbb R^d$ be disjoint nonempty compact sets, each the closure of an open set with $C^\infty$ boundary, let $\Omega=\mathbb R^d\setminus(A\cup B)$, and let $\tau_C$ denote the first hitting time of a set $C$.

(i) There is a unique bounded $q_+\in C^\infty(\Omega)\cap C(\overline\Omega)$ with $Lq_+=0$ in $\Omega$, $q_+=0$ on $\partial A$ and $q_+=1$ on $\partial B$. It satisfies $q_+(x)=\mathbb P_x(\tau_B<\tau_A)$ and $0\le q_+\le 1$ in $\Omega$, with $0<q_+<1$ on every connected component of $\Omega$ whose boundary meets both $\partial A$ and $\partial B$ (at least one such component exists), and the backward committor is $q_-=1-q_+$.

(ii) The reactive current $J_{AB}=\beta^{-1}\rho\nabla q_+$ satisfies $\nabla\cdot J_{AB}=\rho Lq_+=0$ in $\Omega$.

(iii) Let $D$ be any bounded open set with $C^\infty$ boundary $S=\partial D$ such that $A\subset D$ and $\overline D\cap B=\emptyset$, and let $n$ be the outward unit normal of $D$. Then the flux of $J_{AB}$ through $S$ does not depend on $D$ and

$$
\int_S n\cdot J_{AB}d\sigma=k_{AB}:=\beta^{-1}\int_\Omega|\nabla q_+|^2\rho dx\in(0,\infty).
$$

(iv) Almost surely, $k_{AB}=\lim_{T\to\infty}N_T/T$, where $N_T$ is the number of reactive pieces of the trajectory (last exit from $A$ followed by first entrance into $B$) completed in $[0,T]$.

## Context

Transition path theory replaces the search for a single reaction path by the statistics of all reactive trajectories, and it gives exact formulas for reaction rates and reaction tubes in terms of one scalar function, the committor. It is the basis of modern committor-based rate calculations in chemical kinetics.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part (i) follows from elliptic regularity for the Dirichlet problem on the unbounded smooth domain $\Omega$ together with Dynkin's formula and recurrence of the confined diffusion, which identify the bounded solution with the hitting probability, and the strong maximum principle on each connected component of $\Omega$ gives the strict bounds where both boundary values occur. Part (ii) is the identity $\nabla\cdot(\rho\nabla q)=\beta\rho Lq$, a direct computation from $\nabla\rho=-\beta\rho\nabla V$. Part (iii) follows from the divergence theorem on $D\setminus A$, which gives flux independence, and an integration by parts on $\Omega$ using $q_+\in\lbrace 0,1\rbrace$ on $\partial\Omega$ and a vanishing boundary term at infinity, which gives the energy formula. Part (iv) uses the ergodic theorem, the strong Markov property at successive hitting times of $A$ and $B$, and time reversal to count reactive excursions. Prerequisites: ergodicity of confined overdamped Langevin dynamics, Dirichlet problems on unbounded smooth domains, Dynkin's formula for hitting times, and an excursion-counting ergodic theorem.

## Sources

- W. E, E. Vanden-Eijnden, Towards a theory of transition paths, J. Stat. Phys. 123 (2006) 503-523. [doi:10.1007/s10955-005-9003-9](https://doi.org/10.1007/s10955-005-9003-9)
- W. E, E. Vanden-Eijnden, Transition-path theory and path-finding algorithms for the study of rare events, Annu. Rev. Phys. Chem. 61 (2010) 391-420. [doi:10.1146/annurev.physchem.040808.090412](https://doi.org/10.1146/annurev.physchem.040808.090412)
