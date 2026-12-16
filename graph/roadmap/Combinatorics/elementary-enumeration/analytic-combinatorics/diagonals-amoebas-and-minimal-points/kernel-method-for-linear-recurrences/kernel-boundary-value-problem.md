# Boundary-value problem for a constant-coefficient recurrence

Fix $d\ge1$, a finite set $E\subset\mathbb Z^d$ of shifts and complex constants $(c_s)_{s\in E}$. Write $\boldsymbol z^{\boldsymbol t}=z_1^{t_1}\cdots z_d^{t_d}$ for $\boldsymbol t\in\mathbb Z^d$, and compare vectors coordinatewise.

- The **valley** of $E$ is the vector $\boldsymbol p\in\mathbb Z^d$ with $p_j=\min\bigl(\{0\}\cup\{s_j:\boldsymbol s\in E\}\bigr)$ for each $j$; all its coordinates are $\le0$.
- The **kernel polynomial** is

    $$Q(\boldsymbol z)=\boldsymbol z^{-\boldsymbol p}\Bigl(1-\sum_{\boldsymbol s\in E}c_{\boldsymbol s}\,\boldsymbol z^{\boldsymbol s}\Bigr)\in\mathbb C[z_1,\dots,z_d].$$

- A **boundary set** is a set $B\subseteq\mathbb N^d$ that is closed downwards: if $\boldsymbol r\in B$, $\boldsymbol r'\in\mathbb N^d$ and $\boldsymbol r'\le\boldsymbol r$, then $\boldsymbol r'\in B$. Its complement is $Z=\mathbb N^d\setminus B$; either set may be empty. **Boundary values** are complex numbers $(b_{\boldsymbol r})_{\boldsymbol r\in B}$.
- An array $(a_{\boldsymbol r})_{\boldsymbol r\in\mathbb N^d}$ of complex numbers, read as $a_{\boldsymbol t}=0$ for every $\boldsymbol t\in\mathbb Z^d\setminus\mathbb N^d$, is a **solution** of the boundary-value problem $(E,c,B,b)$ when $a_{\boldsymbol r}=b_{\boldsymbol r}$ for all $\boldsymbol r\in B$ and

    $$a_{\boldsymbol r}=\sum_{\boldsymbol s\in E}c_{\boldsymbol s}\,a_{\boldsymbol r-\boldsymbol s}\qquad(\boldsymbol r\in Z).$$

- The **boundary series** is $F_B=\sum_{\boldsymbol r\in B}b_{\boldsymbol r}\boldsymbol z^{\boldsymbol r}$ and, for a solution, the **interior series** is $F_Z=\sum_{\boldsymbol r\in Z}a_{\boldsymbol r}\boldsymbol z^{\boldsymbol r}$, both in $\mathbb C[[z_1,\dots,z_d]]$.
- The **known series** and, for a solution, the **unknown series** are

    $$K(\boldsymbol z)=\sum_{\boldsymbol r\in Z}\ \sum_{\substack{\boldsymbol s\in E\\ \boldsymbol r-\boldsymbol s\in B}}c_{\boldsymbol s}\,b_{\boldsymbol r-\boldsymbol s}\,\boldsymbol z^{\boldsymbol r-\boldsymbol p},\qquad U(\boldsymbol z)=\sum_{\boldsymbol r\in\mathbb Z^d\setminus Z}\ \sum_{\substack{\boldsymbol s\in E\\ \boldsymbol r-\boldsymbol s\in Z}}c_{\boldsymbol s}\,a_{\boldsymbol r-\boldsymbol s}\,\boldsymbol z^{\boldsymbol r-\boldsymbol p}.$$

    The index $\boldsymbol r$ in $U$ runs over $B$ and over the lattice points with a negative coordinate.

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, §2.3, (2.4), printed p. 48, for the recurrence; printed p. 49 for the valley and kernel polynomial; and (2.6) and the definitions of $F_Z$, $F_B$, $K$ and $U$, printed pp. 50–51, for the boundary setup with nonzero valley. The extension of that setup to zero valley is derived here. [Author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf)
