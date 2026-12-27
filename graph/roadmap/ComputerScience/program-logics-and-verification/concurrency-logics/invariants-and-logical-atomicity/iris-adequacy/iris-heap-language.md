# Thread steps in the Iris heap language

Take $\mathrm{Loc}$ to be a countably infinite set of locations, matching the key
set of the [finite partial function camera](../../cameras/finite-partial-function-camera.md).
In the ML-like language of Jung et al., a shared heap $\sigma$ is a finite partial
map from locations $\ell \in \mathrm{Loc}$ to values in $\mathrm{Val}$. Write
$\sigma[\ell \leftarrow v]$ for the heap with entry $\ell$ set to $v$.

The following are the forms displayed in §6.1. As in §2, operations on pairs and
sums are implicit. Write $x$ for a variable, $z$ for an integer, $v,w$ for values,
$e,e_1,e_2$ for expressions and $K$ for a one-hole evaluation context. The hole is
$\square$; $K[e]$ fills it with $e$.

$$
\begin{aligned}
v &::= () \mid z \mid \mathrm{true} \mid \mathrm{false} \mid \ell \mid \lambda x.e \mid \ldots \\
e &::= v \mid x \mid e_1(e_2) \mid \mathrm{fork}\{e\} \mid \mathrm{assert}(e) \\
  &\quad \mid \mathrm{ref}(e) \mid {!}e \mid e_1 \leftarrow e_2 \mid \mathrm{CAS}(e,e_1,e_2) \mid \ldots \\
K &::= \square \mid K(e) \mid v(K) \mid \mathrm{assert}(K) \mid \mathrm{ref}(K) \mid {!}K \\
  &\quad \mid K \leftarrow e \mid v \leftarrow K \mid \mathrm{CAS}(K,e_1,e_2) \\
  &\quad \mid \mathrm{CAS}(v,K,e_2) \mid \mathrm{CAS}(v,w,K) \mid \ldots
\end{aligned}
$$

A head step $(r,\sigma) \to_h (r',\sigma',F)$ replaces the redex $r$ by $r'$,
sets the heap to $\sigma'$ and spawns the list $F$ of expressions. Unless specified,
the heap is unchanged and the list is empty. The rules for the displayed forms are:

- $(\lambda x.e)(v)$ becomes $e[v/x]$, with $v$ substituted for $x$.
- $\mathrm{fork}\{e\}$ becomes the unit value $()$ and spawns $[e]$.
- $\mathrm{assert}(\mathrm{true})$ becomes $()$.
- $\mathrm{ref}(v)$ becomes any $\ell \notin \mathrm{dom}(\sigma)$ and sets the heap to $\sigma[\ell \leftarrow v]$.
- If $\sigma(\ell)=v$, then ${!}\ell$ becomes $v$.
- If $\ell \in \mathrm{dom}(\sigma)$, then $\ell \leftarrow w$ becomes $()$ and sets the heap to $\sigma[\ell \leftarrow w]$.
- Compare-and-set $\mathrm{CAS}(\ell,v,w)$ requires $\ell \in \mathrm{dom}(\sigma)$. If $\sigma(\ell)=v$, it becomes $\mathrm{true}$ and sets the heap to $\sigma[\ell \leftarrow w]$; if $\sigma(\ell)\ne v$, it becomes $\mathrm{false}$.

The per-thread relation $\to_t$ consists of the steps

$$
(K[r],\sigma) \to_t (K[r'],\sigma',F)
\qquad\text{for } (r,\sigma) \to_h (r',\sigma',F).
$$

Here $\mathrm{red}(e,\sigma)$ means that there exist $e',\sigma',F$ with
$(e,\sigma) \to_t (e',\sigma',F)$.

## Depends on

- [Iris language interface and reducibility](../iris-weakest-preconditions.md)

## Proof depends on

None.

## Sources

- R. Jung, R. Krebbers, J.-H. Jourdan, A. Bizjak, L. Birkedal and D. Dreyer, [*Iris from the ground up: a modular foundation for higher-order concurrent separation logic*](https://people.mpi-sws.org/~dreyer/papers/iris-ground-up/paper.pdf), *Journal of Functional Programming* 28, e20 (2018), §2 (p. 6, scope of the syntax), §6.1 and Figure 12 (pp. 44–45, contexts, head steps and thread steps) and §7.3 (p. 59, language interface).
