# The residue inclusion agrees with the scalar map

Let $p$ be prime and write $\mathbb F_p=\mathbb Z/p\mathbb Z$. Let $K$ be a field with a specified $\mathbb F_p$-algebra structure and let $i:\mathbb F_p\to K$ be its scalar map. Write $k_0$ for the smallest subfield of $K$, $j:k_0\hookrightarrow K$ for inclusion, and $e:k_0\to\mathbb F_p$ for the canonical field isomorphism that identifies $k_0$ with the image of $i$ and sends each element back to its residue in $\mathbb F_p$. For every residue $a\in\mathbb F_p$, $j(e^{-1}(a))=i(a)$.

Source: Mathlib, [`Subfield.coe_botEquivZMod_symm_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PrimeField.lean#L85 "Subfield.coe_botEquivZMod_symm_apply").
