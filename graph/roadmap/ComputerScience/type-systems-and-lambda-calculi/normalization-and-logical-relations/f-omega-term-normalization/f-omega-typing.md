# Typing F-omega terms with beta-eta conversion

Fix a kind signature and an admissible term signature $\Theta$. For a context $\Gamma$,
terms $M,N$, types $A,B$ and a kind $K$, the rules below generate the typing judgment
$\Gamma\vdash M:A$. Bound names in terms, types and context entries may be renamed. Each
context extension uses a fresh variable. A judgment with a kind on the right is a kinding
judgment.

- In any valid $\Gamma$, a term variable $x$ declared there has type $\Gamma(x)$ and a term
  constant $c$ has type $\Theta(c)$.
- From $\Gamma,x{:}A\vdash M:B$ infer $\Gamma\vdash (\lambda x{:}A.\,M):A\Rightarrow B$.
- From $\Gamma\vdash M:A\Rightarrow B$ and $\Gamma\vdash N:A$ infer $\Gamma\vdash M\,N:B$.
- From $\Gamma\vdash M:\Pi_K A$ and $\Gamma\vdash B:K$ infer $\Gamma\vdash M[B]:A\,B$.
- From $\Gamma,t{:}K\vdash M:A\,t$ infer $\Gamma\vdash (\Lambda t{:}K.\,M):\Pi_K A$.
  The type variable $t$ must occur free neither in $A$ nor in any type assigned to a term
  variable in $\Gamma$.
- From $\Gamma\vdash M:A$ and $\Gamma\vdash B:\star$ infer $\Gamma\vdash M:B$ whenever
  $A\equiv_{\beta\eta} B$.

## Depends on

- [Syntax and signatures of F-omega](f-omega-syntax.md)
- [Contexts and kinding in F-omega](f-omega-kinding.md)
- [Beta-eta reduction and conversion of F-omega types](f-omega-type-conversion.md)

## Sources

- J. H. Gallier, "On Girard's 'candidats de réductibilité'", in P. Odifreddi (ed.), *Logic and Computer Science*, Academic Press, 1990, [author's copy of 13 November 2012](https://www.cis.upenn.edu/~jean/sngirard.pdf), §14, Definitions 14.6–14.7, pp. 51–52.
