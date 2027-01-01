# Galles-Pearl-Halpern: complete axiomatizations of counterfactuals for recursive and unique-solution causal models

Halpern's axiom systems are sound and complete for counterfactual reasoning: reversibility is needed for models with unique solutions, while recursive models are axiomatized by replacing reversibility with an axiom of recursiveness.

**Theorem (Galles–Pearl–Halpern).** Fix a signature with finitely many endogenous variables, each with a finite range, and the language $\mathcal L_{\mathrm{uniq}}$ of Boolean combinations of counterfactual atoms $X_{\vec y}(\vec u)=x$. Consider the axioms: C0 all propositional tautologies; C1 (equality) $X_{\vec y}(\vec u)=x\Rightarrow X_{\vec y}(\vec u)\neq x'$ for $x\ne x'$; C2 (definiteness) $\bigvee_{x}X_{\vec y}(\vec u)=x$; C3 (composition) $(W_{\vec x}(\vec u)=w\wedge Y_{\vec x}(\vec u)=y)\Rightarrow Y_{\vec xw}(\vec u)=y$ for $W$ not among the variables $\vec X$ set to $\vec x$; C4 (effectiveness) $X_{xw}(\vec u)=x$; C5 (reversibility) $(Y_{\vec xw}(\vec u)=y\wedge W_{\vec xy}(\vec u)=w)\Rightarrow Y_{\vec x}(\vec u)=y$ for distinct variables $Y$ and $W$ that are not among $\vec X$; C6 (recursiveness) $(X_0\rightsquigarrow X_1\wedge\dots\wedge X_{k-1}\rightsquigarrow X_k)\Rightarrow\neg(X_k\rightsquigarrow X_0)$ for every $k\ge1$ and distinct variables $X_0,\dots,X_k$, where $X\rightsquigarrow Y$ abbreviates that $X$ affects $Y$; and the rule of modus ponens. Then (1) C0–C5 with modus ponens are sound and complete for $\mathcal L_{\mathrm{uniq}}$ with respect to causal models in which every submodel has a unique solution; (2) C0–C4 and C6 with modus ponens are sound and complete with respect to recursive causal models. C0–C5 alone are not complete for recursive models over signatures that admit a cyclic model with unique solutions in all submodels, such as three variables with values $\{0,1,2\}$: this model satisfies C0–C5 and violates C6. Galles and Pearl showed that C1–C4 together with an axiom expressing a fixed causal ordering characterize the models respecting that ordering.

## Expansion

Soundness is checked directly from the definition of submodels; reversibility follows from composition and recursiveness, which is why it is omitted from the recursive system. Completeness builds, for a consistent set of formulas maximal with respect to the axioms, a causal model satisfying it by reading structural equations off the counterfactual values, unique solvability being secured by reversibility or by recursiveness. Halpern's three-variable cyclic example with values $\{0,1,2\}$ shows that C6 is needed for such signatures; longer cycles, over signatures with more variables, show that no bound on $k$ suffices for all signatures. A good expansion adds pages for the counterfactual language, each axiom with its soundness proof, the canonical-model construction and the cyclic counterexample.

## Depends on

- [Composition](../../probabilistic-graphical-models/natural-direct-and-indirect-effects/nested-counterfactual-self.md)
- [Effectiveness](../../probabilistic-graphical-models/structural-causal-models-and-counterfactuals/counterfactual-of-mem.md)
- [Consistency](../../probabilistic-graphical-models/structural-causal-models-and-counterfactuals/counterfactual-eq-solve.md)
- [Finite recursive structural causal model](../../probabilistic-graphical-models/structural-causal-models-and-counterfactuals/finite-scm.md)

## Proof depends on

- [Composition](../../probabilistic-graphical-models/natural-direct-and-indirect-effects/nested-counterfactual-self.md)
- [Effectiveness](../../probabilistic-graphical-models/structural-causal-models-and-counterfactuals/counterfactual-of-mem.md)
- [Consistency](../../probabilistic-graphical-models/structural-causal-models-and-counterfactuals/counterfactual-eq-solve.md)
- [Finite recursive structural causal model](../../probabilistic-graphical-models/structural-causal-models-and-counterfactuals/finite-scm.md)

## Sources

- J. Y. Halpern, *Axiomatizing causal reasoning*, Journal of Artificial Intelligence Research 12:317-337, 2000. Section 3 (axioms C0-C6, Example 3.1, Theorem 3.2 and the axiom Ord). <https://doi.org/10.1613/jair.648>
- D. Galles, J. Pearl, *An axiomatic characterization of causal counterfactuals*, Foundations of Science 3(1):151-182, 1998. Sections 3-4 (composition, effectiveness, reversibility; completeness for a fixed causal ordering). <https://doi.org/10.1023/A:1009602825894>
