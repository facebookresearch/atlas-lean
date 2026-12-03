# A Hilbert module over the unitized coefficient algebra

For a possibly nonunital complex C*-algebra B and a complete norm-compatible right Hilbert B-module E, the original carrier becomes a complete unital Hilbert B+-module by x*(lambda,b)=lambda*x+x*b and ⟨x,y⟩_(B+)=iota_B(⟨x,y⟩_B). Its original norm and topology are retained, the original B action is recovered on (0,b), and the closed B-span is still E. No sigma-unitality, fullness or nonzero-space assumption is required.

## Proof sketch

Expand ((x*(lambda,b))*(mu,c))=lambda*mu*x+mu*(x*b)+lambda*(x*c)+x*(bc), which equals the action of (lambda,b)(mu,c). The unit (1,0) acts identically. Additivity and complex linearity of the pairing are inherited; ⟨x,y*(lambda,b)⟩ maps to lambda*iota(⟨x,y⟩)+iota(⟨x,y⟩)*iota(b), the required B+-linearity. Star symmetry is preserved by iota. Since iota is a star homomorphism of C*-algebras it preserves positivity (apply it to a positive square-root factor), and its injectivity preserves positive definiteness. The separate norm_inr comparison gives ||⟨x,x⟩_(B+)||=||⟨x,x⟩_B||=||x||², so the specified norm, topology and completeness are unchanged. Right module factorization gives x=y*b for every x and hence the original closed EB-span remains E.

## Depends on

- [C-star modules with a specified norm](../gns-construction/hilbert-cstar-modules-and-weights/norm-compatible-right-cstar-modules.md)
- [Coefficient inclusion into a unitization](unitization-coefficient-inclusion.md)

## Proof depends on

- [The unitization preserves the coefficient norm](unitization-coefficient-norm.md)
- [Exists right factor](../../not-yet-classified/factorization/exists-right-factor.md)

## Sources

- Bruce Blackadar, K-Theory for Operator Algebras, second edition, MSRI Publications 5, Cambridge University Press, 1998; slightly corrected author copy — [source edition](https://bruceblackadar.com/Mathematics/book6.pdf), Theorem13.6.2, opening unitization reduction and EB=E passage, printed p.112; §13.1 Hilbert-module axioms.

- Bruce Blackadar, *K-Theory for Operator Algebras*, second edition, Cambridge University Press, 1998, Theorem 13.6.2 and the opening unitization reduction in its proof.
