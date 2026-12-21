# Translations preserving a power-invariant set

For a commutative group $G$, an integer $n$ and a set $S\subseteq G$, assume the preimage of $S$ under $x\mapsto x^n$ equals $S$. If $g^{n^j}=1$ for some natural $j$, then the translate $gS$ equals $S$.

## Idea

Iterate the power map until the factor $g$ becomes the identity. At that stage $gx$ and $x$ have the same image, and preimage invariance transfers their membership back to $S$.

## Statements

- [Invariance under iterated power torsion](invariance-under-iterated-power-torsion.md) (`smul_eq_self_of_preimage_zpow_eq_self`)
