# Folded singularities of the lactotroph model

In the singular limit of the pituitary lactotroph model the voltage equation becomes an algebraic constraint whose solution set, the critical manifold, is a folded surface; the slow flow on it is singular along the folds, and a time rescaling gives a desingularized flow whose equilibria on the folds, the folded singularities, organize canard-induced small oscillations.

**Setting.** In the [pituitary lactotroph model with an A-type current](pituitary-lactotroph-model-with-a-type-current.md), let $g_{\max}f(V,e,n)=-(I_{Ca}+I_K+I_A+I_L)$, and assume $V_{Ca}\ne V_K$ (the source's values are $V_{Ca}=50$ mV and $V_K=-75$ mV).

**Definition.**

1. The *critical manifold* is $S=\{(V,e,n)\in\mathbb R^3: f(V,e,n)=0\}$. Since $f$ is affine in $n$,

$$n=n(e,V)=-\frac1{g_K}\Bigl[g_{Ca}\,m_\infty(V)\,\frac{V-V_{Ca}}{V-V_K}+g_A\,a_\infty(V)\,e+g_L\Bigr]\qquad(V\ne V_K),$$

so the part of $S$ with $V\ne V_K$ is the graph of $n(e,V)$ over $\{(e,V):V\ne V_K\}$. Since $V_{Ca}\ne V_K$, $S$ has no point with $V=V_K$ (there $g_{\max}f=-g_{Ca}m_\infty(V_K)(V_K-V_{Ca})\ne0$), so all of $S$ is this graph. Its sheets where $\partial f/\partial V<0$ are attracting and the sheet where $\partial f/\partial V>0$ is repelling for the *layer problem* $dV/dt_1=f(V,e,n)$, $de/dt_1=dn/dt_1=0$. The *fold set* consists of points of $S$ with $\partial f/\partial V=0$. The source denotes its fold curves in the analyzed parameter regime by $L^\pm$; this does not assert that every admissible parameter choice has exactly two fold curves. A fold point is *nondegenerate* if moreover $\partial^2f/\partial V^2\ne0$ there.

2. The *reduced flow* on $S$, in the coordinates $(V,e)$ with $n=n(e,V)$, is

$$-\frac{\partial f}{\partial V}\,\frac{dV}{dt}=\frac{e_\infty-e}{\tau_e}\,\frac{\partial f}{\partial e}+\frac{n_\infty-n}{\tau_n}\,\frac{\partial f}{\partial n},\qquad \frac{de}{dt}=\frac{e_\infty-e}{\tau_e},$$

singular on $L^\pm$. Away from the fold set, change time along each solution by $dt/d\tau=-\partial f/\partial V$, a state-dependent rescaling and not multiplication of time by a constant; this gives the *desingularized system*

$$\frac{dV}{d\tau}=F(V,e,n)\equiv\frac{e_\infty-e}{\tau_e}\,\frac{\partial f}{\partial e}+\frac{n_\infty-n}{\tau_n}\,\frac{\partial f}{\partial n},\qquad \frac{de}{d\tau}=-\frac{e_\infty-e}{\tau_e}\,\frac{\partial f}{\partial V},$$

whose right-hand sides, written on the chart $(V,e)$ with $n=n(e,V)$ substituted, are defined on the whole chart, including the fold set. Away from the fold set its orbits agree with those of the reduced flow on the attracting sheets, where $dt/d\tau>0$, and have reversed direction on the repelling sheet, where $dt/d\tau<0$.

3. A *folded singularity* is an equilibrium of the desingularized system on a fold curve: $f=0$, $F=0$ and $\partial f/\partial V=0$. An *ordinary singularity* is an equilibrium of the desingularized system with $\partial f/\partial V\ne0$; it satisfies $f=0$, $n=n_\infty(V)$, $e=e_\infty(V)$ and is an equilibrium of the full model. At a folded singularity that is a nondegenerate fold point, this page uses the names *folded node*, *folded saddle* and *folded focus* when the linearization has, respectively, two distinct nonzero real eigenvalues of the same sign, two real eigenvalues of opposite signs, or a nonreal conjugate pair with nonzero real part. These are page restrictions for these names, not an exhaustive classification of all folded singularities.

## Context

The source finds, from the computed eigenvalues for $g_A=g_K=4$ nS (and for $g_A=0.2$ nS, $g_K=4$ nS), a folded node on the fold curve $L^+$, and a singular periodic orbit that returns into its funnel; by canard theory this yields mixed-mode oscillations for small $\varepsilon$, whose small oscillations, of amplitude $O(\sqrt\varepsilon)$, are the spikes of pseudo-plateau bursting. Those are applications of general theorems to numerically computed objects, not statements proved here.

## Depends on

- [Pituitary lactotroph model with an A-type current](pituitary-lactotroph-model-with-a-type-current.md)

## Proof depends on

None.

## Expansion

This page collects definitions. The formula for $n(e,V)$ solves $f=0$ for $n$, using that $I_K$ is the only term containing $n$; it requires $V\ne V_K$, where the source's quotient is defined. The reduced flow follows by differentiating $f(V,e,n)=0$ along solutions and substituting the slow equations. The source writes the rescaling as $\tau\equiv-(\partial f/\partial V)^{-1}t$; this page reads it as the state-dependent change of time $dt=-(\partial f/\partial V)\,d\tau$ along solutions, which is how the source uses it to obtain (5.11)–(5.12). The assumption $V_{Ca}\ne V_K$ and the nondegeneracy condition for the classification are this page's.

## Sources

- T. Vo, R. Bertram, J. Tabak and M. Wechselberger, "Mixed mode oscillations as a mechanism for pseudo-plateau bursting", *Journal of Computational Neuroscience* 28(3) (2010) 443–458, <https://doi.org/10.1007/s10827-010-0226-7>; author manuscript of the published article read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC3151174/> (PubMed Central author manuscript; MathML displays; numbering is the manuscript's): Section 5, Eqs. (5.4)–(5.17) (critical manifold, the graph $n(e,V)$, reduced and desingularized systems, layer problem and the stability of the sheets); Section 6, Eqs. (6.1)–(6.9) (folded and ordinary singularities and their classification) and the discussion of the folded node and canards.
