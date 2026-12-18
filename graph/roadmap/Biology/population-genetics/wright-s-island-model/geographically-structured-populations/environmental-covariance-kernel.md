# Environmental covariance kernel

Let $d\ge1$ be an integer and let $(\Omega_\xi,\mathcal F_\xi,\mathbb P_\xi)$ be a probability space. Let $\xi:\Omega_\xi\times\mathbb R^d\to\{-1,1\}$ be measurable for $\mathcal F_\xi\otimes\mathcal B(\mathbb R^d)$, where $\mathcal B(\mathbb R^d)$ is the Borel sigma-algebra and $\{-1,1\}$ has the discrete sigma-algebra. Write $\xi(x)$ for $\xi(\cdot,x)$ and suppose $\mathbb P_\xi(\xi(x)=1)=\mathbb P_\xi(\xi(x)=-1)=1/2$ at every $x\in\mathbb R^d$. Its environmental covariance kernel is $g(x,y)=\mathbb E_\xi[\xi(x)\xi(y)]$, with expectation taken under $\mathbb P_\xi$. The kernel satisfies the diagonal Lipschitz condition if there exists a finite $C\ge0$ such that $|g(x,x)-g(x,y)|\le C|x-y|$ for all $x,y\in\mathbb R^d$, where $|x-y|$ is Euclidean distance.

## Depends on

None.

## Proof depends on

None.

## Sources

- N. Biswas, A. M. Etheridge and A. Klimek, The spatial Lambda-Fleming-Viot process with fluctuating selection, Electron. J. Probab. 26 (2021), article 25, doi:10.1214/21-EJP593, Sections 4.1–4.2, especially equation (4.3), p. 15.
