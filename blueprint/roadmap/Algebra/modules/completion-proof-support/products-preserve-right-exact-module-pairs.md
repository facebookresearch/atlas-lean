# Products preserve right-exact module pairs

Let R be a ring, I any index type, and for each i∈I let A_i→B_i→C_i be R-linear maps f_i,g_i with im(f_i)=ker(g_i) and g_i surjective. Then the coordinatewise pair ∏_iA_i→∏_iB_i→∏_iC_i is exact, and its second map is surjective. The index type, individual modules and ranks are unrestricted, including an empty index.

## Proof sketch

For a family c=(c_i), choose b_i with g_i(b_i)=c_i and assemble b=(b_i), proving surjectivity. A family b is in the kernel of the second map exactly when every b_i is in ker(g_i)=im(f_i). Choose a_i with f_i(a_i)=b_i and assemble a=(a_i). This proves equality of image and kernel. The choices are ordinary classical choice, not a finite-product hypothesis.

## Depends on

- [Module](../module.md)

## Sources

- The Stacks Project, Proposition10.89.3, [Tag059K](https://stacks.math.columbia.edu/tag/059K), proof of (1)⇒(2): the product row is exact. The coordinatewise proof here exposes the unrestricted product step.
