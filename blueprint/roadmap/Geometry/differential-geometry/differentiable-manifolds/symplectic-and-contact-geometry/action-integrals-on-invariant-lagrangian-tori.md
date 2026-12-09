# Action integrals on invariant Lagrangian tori

On a Lagrangian submanifold of a cotangent bundle, such as an invariant torus of an integrable system, the action $\oint p\cdot dq$ around a closed curve depends only on the curve's homology class, so the quantum condition $\oint p\cdot dq\in h\mathbb Z$ is a statement about the torus, not about coordinates.

Let $Q$ be a smooth manifold of dimension $n\ge1$, $M=T^*Q$ with its Liouville one-form $\lambda$ (in canonical coordinates $\lambda=\sum_ip_i\,dq^i$) and symplectic form $\omega=d\lambda$. Let $\Lambda\subset M$ be an embedded $n$-dimensional submanifold with $\omega|_\Lambda=0$ (Lagrangian). Then:

1. for piecewise $C^1$ closed curves $\gamma_0,\gamma_1$ in $\Lambda$ whose difference is the boundary of a piecewise smooth singular $2$-chain in $\Lambda$,

    $$\oint_{\gamma_0}\lambda=\oint_{\gamma_1}\lambda ;$$

2. integration extends additively to piecewise smooth $1$-cycles: $[\sum_j n_j\gamma_j]\mapsto\sum_j n_j\int_{\gamma_j}\lambda$ is a well-defined homomorphism $H_1(\Lambda;\mathbb Z)\to\mathbb R$. This formulation also applies when $\Lambda$ is disconnected;
3. if $\Lambda$ is diffeomorphic to the torus $T^n$ and $\gamma_1,\dots,\gamma_n$ represent a basis of $H_1(\Lambda;\mathbb Z)\cong\mathbb Z^n$, then for $h>0$ the condition $\oint_\gamma\lambda\in h\mathbb Z$ for every closed curve $\gamma$ in $\Lambda$ holds if and only if $\oint_{\gamma_k}\lambda\in h\mathbb Z$ for $k=1,\dots,n$.

## Depends on

- [Smooth one-forms](weinstein-conjecture/one-form.md)
- [Exterior derivative of a one-form](weinstein-conjecture/is-exterior-derivative.md)

## Proof depends on

None.

## Expansion

A good expansion of this node states:

- the cotangent bundle of a smooth manifold with its Liouville one-form and the symplectic form $d\lambda$;
- Lagrangian submanifolds of a symplectic manifold;
- the integral of a smooth one-form along a piecewise $C^1$ curve in a manifold, and Stokes' theorem for piecewise smooth singular $2$-chains, building on the pages for smooth forms and the exterior derivative under the Weinstein conjecture;
- singular first homology with piecewise smooth representatives, and the homomorphism $H_1\to\mathbb R$ given by integrating a closed one-form.

With these, the proof is short. The restriction $\lambda|_\Lambda$ is closed, since $d(\lambda|_\Lambda)=\omega|_\Lambda=0$; Bates and Weinstein state this for every Lagrangian immersion into a cotangent bundle and call the resulting class in $H^1(\Lambda;\mathbb R)$ the Liouville class (they write $\omega=-d\lambda$, which gives the same Lagrangian condition). Stokes' theorem for the $2$-chain $c$ with $\partial c=\gamma_0-\gamma_1$ gives $\oint_{\gamma_0}\lambda-\oint_{\gamma_1}\lambda=\int_cd\lambda=0$. Integration is additive on chains, and Stokes gives zero on boundaries, proving item 2; the values $\oint_\gamma\lambda$ are the periods of the closed form $\lambda|_\Lambda$ in Bates and Weinstein's sense. Item 3 follows because every class is an integer combination of the basis. For a Liouville-integrable system on a compact connected regular level set, the [Liouville–Arnold theorem](liouville-arnold-theorem/liouville-arnold.md) supplies the invariant tori to which item 3 applies.

Einstein proposed item 3's condition in 1917 in place of the Sommerfeld–Epstein rule $\oint p_k\,dq_k=n_kh$, which depends on choosing separating coordinates. The period condition in item 3 makes sense on a given torus whether or not any one trajectory is dense in it. For the later semiclassical refinement involving the Maslov class, see Bates and Weinstein, Definition 4.28. That refinement is not assumed here.

## Sources

- A. Einstein, Zum Quantensatz von Sommerfeld und Epstein, *Verhandlungen der Deutschen Physikalischen Gesellschaft* 19 (1917) 82–92.
- S. Bates and A. Weinstein, *Lectures on the Geometry of Quantization*, Berkeley Mathematics Lecture Notes, American Mathematical Society, 1997; [the authors' manuscript](https://math.berkeley.edu/~alanw/GofQ.pdf), Section 3.2, the paragraph after Example 3.27 (Liouville class, p. 30), and Section 4.1, Example 4.2 (periods, p. 37).
- A. D. Stone, Einstein's unknown insight and the problem of quantizing chaos, *Physics Today* 58 (2005) 37–43, [doi:10.1063/1.2062917](https://doi.org/10.1063/1.2062917).
