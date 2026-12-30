# The marked append choreography for binary Post correspondence

**Definition.** Let $P=((s_i,t_i))_{i=1}^n$ be a list of $n\ge1$ pairs of finite binary words, possibly empty. Write juxtaposition for word concatenation and $\epsilon$ for the empty word. Let $h$ be the word homomorphism given by $h(0)=00$ and $h(1)=01$, and let $c_i=1^i$ be the binary word of $i$ copies of the bit $1$. Choose distinct participants $A,B,A_1,\ldots,A_n$ and distinct service names $a,b$. The initial store $\sigma_P$ sets $str_1@A,str_2@A,tmp_1@B,tmp_2@B$ to $\epsilon$ and $r@B$ to $c_1$. Here $str_1,str_2$ are the stored results, $tmp_1,tmp_2$ are copies used during one append round, and $r$ stores the tag of an index.

For each $i$, include the writer

$$
W_i=\mu X_i.\bigl(A_i\to B:a(k).\ A_i\to B:k\langle c_i,r\rangle.\ X_i\bigr).
$$

In this notation $U\to V:d(k)$ opens a session on service $d$ with a fresh session channel bound to $k$; $U\to V:k\langle e,z\rangle$ sends the value of $e$ at $U$ to the variable $z@V$; and $\mu X.C$ binds the recursion variable $X$ in $C$. The appending component is

$$
\operatorname{Append}_P=\mu X.\bigl(A\to B:b(k).\ A\to B:k\langle str_1,tmp_1\rangle.\ A\to B:k\langle str_2,tmp_2\rangle.\ D(k,X)\bigr).
$$

Here $D(k,X)$ is the nested conditional that tests $r@B=c_1,\ldots,r@B=c_{n-1}$ in order, taking branch $i$ at the first true test and branch $n$ otherwise. For $n=1$ there is only branch $1$, with no test. Branch $i$ is

$$
B\to A:k\langle 1\,tmp_1\,h(s_i),str_1\rangle.\ B\to A:k\langle tmp_2\,h(t_i),str_2\rangle.\ B\to A:k\langle tmp_1\,h(s_i),str_1\rangle.\ X.
$$

The first expression prefixes the literal bit $1$; $h(s_i)$ and $h(t_i)$ are constants computed from $P$. The full configuration is $(\sigma_P,C_P)$, where $C_P=W_1\mid\cdots\mid W_n\mid\operatorname{Append}_P$ and $\mid$ is parallel composition. Every session on $a$ carries one string to $B$; every session on $b$ carries two strings to $B$ and three to $A$. All branches use the same directions and types. This is a variant of the source's encoding: it retains the separate index writers and the copy-and-return loop, but changes the return sequence so the store records whether an update is in progress.

## Depends on

- [The global calculus of choreographies](global-calculus.md)

## Sources

- Marco Carbone, Davide Grohmann, Thomas T. Hildebrandt, and Hugo A. López, "A Logic for Choreographies," *Electronic Proceedings in Theoretical Computer Science* 69 (2011), pp. 29–43, <https://doi.org/10.4204/EPTCS.69.3>; [arXiv version 1](https://arxiv.org/pdf/1110.4159v1), Definition 2.1 (p. 31), Table 1 (p. 32), and Definitions 4.1 and 4.2 (pp. 37–38). The binary tags and marked return sequence are modifications of Definition 4.2.
