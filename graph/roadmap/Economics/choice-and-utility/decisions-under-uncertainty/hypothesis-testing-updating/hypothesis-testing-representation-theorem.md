# Axiomatization of hypothesis-testing updating

_Setting._ Let $\Omega$ be a finite nonempty set of states, $\Sigma$ the set of its nonempty subsets (events), and $\Delta(\Omega)$ the set of probabilities on $\Omega$. Beliefs over beliefs used below are finitely supported Borel probabilities on $\Delta(\Omega)$. Let $X$ be a nonempty convex subset of a real vector space and $\mathcal F = X^\Omega$ the set of acts, mixed statewise, with consequences identified with constant acts; $fAg$ equals $f$ on $A$ and $g$ off $A$. The primitive is a family $\{\succsim_A\}_{A\in\Sigma}$ of complete, transitive, nondegenerate preferences on $\mathcal F$, where nondegeneracy means that for each $A$ there are acts $f,g$ with $f\succsim_A g$ and $g\not\succsim_A f$. The relation $\succsim_A$ is the preference after learning that the state lies in $A$. A subset $B\subseteq\Omega$, possibly empty, is $\succsim$-null if $fBg\sim g$ for all acts $f,g$.

For $\pi\in\Delta(\Omega)$ with $\pi(A)>0$, $BU(\pi,A)(B)=\pi(A\cap B)/\pi(A)$. For a finitely supported probability $\rho$ over state probabilities, write $Z_\rho(A)=\sum_{\pi\in\operatorname{supp}\rho}\pi(A)\rho(\pi)$. When $Z_\rho(A)>0$, $BU(\rho,A)(\pi)=\pi(A)\rho(\pi)/Z_\rho(A)$.

The axioms, for all $A\in\Sigma$ and acts $f,g,h$:

- WbP: (i) $\{\alpha\in[0,1]:\alpha f+(1-\alpha)g\succsim_A h\}$ and $\{\alpha\in[0,1]:h\succsim_A\alpha f+(1-\alpha)g\}$ are closed in $[0,1]$; (ii) for $\alpha\in(0,1)$, $f\succsim_A g$ iff $\alpha f+(1-\alpha)h\succsim_A\alpha g+(1-\alpha)h$; (iii) $f(\omega)\succsim_A g(\omega)$ for all $\omega$ implies $f\succsim_A g$; (iv) for consequences $x,y$, $x\succsim_A y$ iff $x\succsim_\Omega y$.
- Consequentialism: if $f(\omega)=g(\omega)$ for all $\omega\in A$, then $f\sim_A g$.
- Dynamic coherence: for any finite nonempty cycle of events $A_1,\dots,A_n$, if $\Omega\setminus A_{i+1}$ is $\succsim_{A_i}$-null for $i=1,\dots,n-1$ and $\Omega\setminus A_1$ is $\succsim_{A_n}$-null, then $\succsim_{A_1}=\succsim_{A_n}$.
- Dynamic consistency: for $A\in\Sigma$ not $\succsim_\Omega$-null, $f\succsim_A g$ iff $fAg\succsim_\Omega g$.

A hypothesis-testing representation is a triple $(u,\rho,\epsilon)$ of a nonconstant affine $u:X\to\mathbb R$, meaning $u(\alpha x+(1-\alpha)y)=\alpha u(x)+(1-\alpha)u(y)$ for every $x,y\in X$ and $\alpha\in[0,1]$, a finitely supported probability $\rho$ over state probabilities, and $\epsilon\in[0,1)$, together with a family $(\pi_A)_{A\in\Sigma}$ of state probabilities such that:

(i) for every $A\in\Sigma$ and acts $f,g$,

$$f\succsim_A g\quad\Longleftrightarrow\quad\sum_\omega\pi_A(\omega)u(f(\omega))\geq\sum_\omega\pi_A(\omega)u(g(\omega));$$

(ii) $\{\pi_\Omega\}=\arg\max_{\pi\in\Delta(\Omega)}\rho(\pi)$;

(iii) for every $A\in\Sigma$, $\pi_A=BU(\pi_\Omega,A)$ if $\pi_\Omega(A)>\epsilon$. Otherwise, $\pi_A=BU(\pi_A^*,A)$, where $\{\pi_A^*\}=\arg\max_{\pi\in\Delta(\Omega)}BU(\rho,A)(\pi)$. Every Bayesian normalization has positive evidence: the first branch requires $\pi_\Omega(A)>0$, and the second requires $Z_\rho(A)>0$ and $\pi_A^*(A)>0$. Both displayed argmax sets are singletons.

The representation is minimal if no $\epsilon'\in[0,1)$ with $\epsilon'<\epsilon$ makes $(u,\rho,\epsilon')$ a hypothesis-testing representation of the same preference family, keeping $u$ and $\rho$ fixed.

**Theorem.** A family $\{\succsim_A\}_{A\in\Sigma}$ satisfies WbP, consequentialism and dynamic coherence if and only if it admits a minimal hypothesis-testing representation $(u,\rho,\epsilon)$. Moreover, for every minimal hypothesis-testing representation of that family, $\epsilon=0$ if and only if the family satisfies dynamic consistency.

## Expansion

Statement prerequisites:

None beyond the definitions on this page.

## Sources

- P. Ortoleva, "Modeling the change of paradigm: non-Bayesian reactions to unexpected news", *American Economic Review* 102(6) (2012), 2410–2436, <https://doi.org/10.1257/aer.102.6.2410>, Section II.A (states, consequences, events, beliefs and beliefs over beliefs, acts, the primitive family with footnote 9, Definition 1 null events), Section II.B (Axioms 1–4), Section III.A (Bayesian updates (1)–(2), Definition 2) and Section III.B (Definition 3, Theorem 1).
