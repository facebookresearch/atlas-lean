# Noncommutative Grothendieck inequality for bounded bilinear forms

For nonzero complex C*-algebras A,B and a bounded bilinear form b:A×B→C, there are states f1,f2 on A and g1,g2 on B such that $|b(x,y)|\le\|b\|[f_1(x^*x)+f_2(xx^*)]^{1/2}[g_1(yy^*)+g_2(y^*y)]^{1/2}$. The norm is the ordinary bounded bilinear norm; no exactness hypothesis is imposed.

## Proof sketch

First assume unital A,B. The finite four-state lemma makes the best admissible constant C(u) finite, and weak-star compactness attains it. For x=u_x|x|,y=u_y|y|, apply three-lines to the analytic scalar form h(z)=u(u_x|x|^z,u_y|y|^z) on epsilon≤Re z≤2. The epsilon boundary uses the ordinary norm and the2 boundary uses C(u), giving in the epsilon→0 limit the fourth-power bound with constant sqrt(C(u)||u||). Apply this bound to common Steinhaus sums X=sum s_i x_i, Y=sum conjugate(s_i)y_i; their pairing average is sum u(x_i,y_i). Scalar Hölder and the row-column fourth-moment lemma give the corresponding finite-family estimate with the same constant. Four-state separation therefore shows C(u)≤sqrt(C(u)||u||), so C(u)≤||u||. Extend a nonunital form to A**×B**, apply this unital result, and enlarge each restricted positive contraction to a state. The zero form is immediate. The labels of the two B states may be interchanged to match the displayed orientation.

## Depends on

- [C*-algebra, not necessarily with an identity element](../../../operator-algebras/cstar-foundations/cstar-algebra.md)
- [States on complex C*-algebras](../../../operator-algebras/gns-construction/cstar-state.md)

## Proof depends on

- [A finite four-state bound for arbitrary bounded forms](bounded-form-proof/four-state-interpolation/finite-four-state-domination.md)
- [Weak-star compactness of a unital state space](../../../operator-algebras/operator-k-theory/cstar-algebra-structure/states-and-positivity/unital-state-space-compactness.md)
- [Analytic complex powers of a polar element](../../../operator-algebras/operator-k-theory/cstar-algebra-structure/representations-and-biduals/proof-foundations/representations-and-norms/polar-complex-powers-analytic.md)
- [Hadamard three-lines inequality in a normed complex space](../../interpolation-of-banach-couples/complex-interpolation/three-lines.md)
- [The row-column fourth moment of Steinhaus sums](bounded-form-proof/four-state-interpolation/steinhaus-fourth-moment-cstar.md)
- [Four-state domination from row-column family estimates](bounded-form-proof/four-state-interpolation/four-state-domination-from-families.md)
- [Norm-preserving iterated bidual extension of a bilinear form](bounded-form-proof/four-state-interpolation/iterated-bidual-bilinear-extension.md)
- [A positive contraction is dominated by a state](../../../operator-algebras/operator-k-theory/cstar-algebra-structure/states-and-positivity/positive-functional-state-domination.md)

## Sources

- Uffe Haagerup, The Grothendieck inequality for bilinear forms on C*-algebras, Advances in Mathematics 56 (1985), 93–116, DOI 10.1016/0001-8708(85)90026-X; scan of the published original — [source edition](https://www.isibang.ac.in/~soumyashant/misc/collected-works-of-haagerup/1980s/1985_The_Grothendieck_inequality_for_bilinear_forms_on_C-star_algebras.pdf), Theorem1.1, printed p.94; complete proof via Proposition3.7 and Lemmas4.1–4.3, printed pp.107–115.
- Gilles Pisier, Grothendieck’s Theorem, past and present, Bulletin of the AMS 49 (2012), 237–323, DOI 10.1090/S0273-0979-2011-01348-9; arXiv:1101.4195v3 fixed author version — [source edition](https://arxiv.org/pdf/1101.4195v3), Theorem7.1 and equations(7.1)–(7.3), author pp.23–24.

- Gilles Pisier, Grothendieck’s Theorem, past and present, Bulletin of the AMS 49 (2012), 237–323, DOI 10.1090/S0273-0979-2011-01348-9; arXiv:1101.4195 1101.4195v3 fixed author version — [checked edition](https://arxiv.org/pdf/1101.4195v3), Theorem 7.1 and equations (7.1)–(7.3), author pp. 23–24.
