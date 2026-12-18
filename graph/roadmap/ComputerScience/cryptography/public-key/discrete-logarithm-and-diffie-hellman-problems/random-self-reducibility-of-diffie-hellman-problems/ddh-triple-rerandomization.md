# Rerandomization of DDH triples with a fixed first coordinate

In a group $G$ of prime order $q$ with generator $g$, fix $u = g^{\alpha}$ and map $(v, w)$ to $(v^*, w^*) = (g^{\sigma} v^{\tau},\ u^{\sigma} w^{\tau})$ for independent uniform $\sigma, \tau \in \mathbb{Z}_q$. (a) If $(u, v, w)$ is a Diffie–Hellman triple, $(u, v^*, w^*)$ is a uniform Diffie–Hellman triple with first coordinate $u$. (b) If $(u, v, w)$ is not a Diffie–Hellman triple, $(v^*, w^*)$ is uniform on $G^2$.

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, January 2023, Exercise 10.8 (p. 425).
