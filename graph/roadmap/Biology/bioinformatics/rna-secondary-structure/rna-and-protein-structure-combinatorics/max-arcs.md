# Largest number of arcs of a regular simple stack

`maxArcs m n` is the Nussinov value
`nussinov (fun _ _ : Unit => True) (m - 1) (List.replicate n ())`, the largest number of pairs of
a secondary structure on $n$ unit bases with every pair allowed and minimum hairpin $m - 1$ (by
`card_le_nussinov` and `exists_isStructure_card_eq`), that is, the largest number of arcs of an
$m$-regular simple stack on $[n]$.

## Sources

- Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Section 1 (optimal structures in the Nussinov–Jacobson energy model); Nussinov, Pieczenik, Griggs and Kleitman (1978).
