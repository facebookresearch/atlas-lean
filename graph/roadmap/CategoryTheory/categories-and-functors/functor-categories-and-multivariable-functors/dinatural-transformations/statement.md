# Dinatural transformations: definition

For bifunctors $F,G:C^{\mathrm{op}}\times C\to D$, a dinatural transformation has components $a_X:F(X,X)\to G(X,X)$. For each arrow $f:X\to Y$, the two maps from $F(Y,X)$ to $G(X,Y)$ must coincide: $G(1,f)\circ a_X\circ F(f,1)=G(f,1)\circ a_Y\circ F(1,f)$.

Source: Mathlib, [`CategoryTheory.DinatTrans`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/DinatTrans.lean#L38 "CategoryTheory.DinatTrans").
