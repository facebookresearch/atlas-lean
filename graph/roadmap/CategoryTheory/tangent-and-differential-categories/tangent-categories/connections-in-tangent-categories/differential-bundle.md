# Differential bundles

Let $(\mathcal X,\mathbb T)$ be a [tangent category](../tangent-structures/tangent-structure.md)
with $\mathbb T=(T,p,0,+,\ell,c)$. A **differential bundle** $\mathsf q=(q,+_q,0_q,\lambda)$ over an
object $M$ consists of an additive bundle $(q:E\to M,\;+_q:E_2\to E,\;0_q:M\to E)$ and a morphism
$\lambda:E\to TE$, the *lift*, such that

1. the finite wide pullbacks $E_n$ of $q$ along itself exist and are preserved by every $T^m$;
2. for all $n,m,k\in\mathbb N$ the pullback of $E_n\to M$ along the projection $T^mM\to M$ exists
   and is preserved by $T^k$;
3. $(\lambda,0_M)$ is a morphism of additive bundles from $(q,+_q,0_q)$ to
   $(T(q),T(+_q),T(0_q))$;
4. $(\lambda,0_q)$ is a morphism of additive bundles from $(q,+_q,0_q)$ to $(p_E,+_E,0_E)$;
5. universality of the lift: the square formed by
   $\mu=T(+_q)\circ\langle\lambda\circ\pi_0,\,0_E\circ\pi_1\rangle:E_2\to TE$, $T(q):TE\to TM$,
   $q\circ\pi_0=q\circ\pi_1:E_2\to M$ and $0_M:M\to TM$ is a pullback;
6. $\ell_E\circ\lambda=T(\lambda)\circ\lambda$.

Equivalently to 5, $\mu$ is an equalizer of $T(q)$ and $0_M\circ q\circ p_E:TE\to TM$.

A *bundle morphism* from $\mathsf q$ to a differential bundle $\mathsf q'$ on $E'$ over $M'$ is a
pair $f_1:E\to E'$, $f_0:M\to M'$ with $q'\circ f_1=f_0\circ q$; it is *linear* if it preserves the
lift, $\lambda'\circ f_1=T(f_1)\circ\lambda$. Linear bundle morphisms preserve addition and zero.

For example, in every tangent category the tangent bundle $(p_M,+_M,0_M,\ell_M)$ of an object $M$
is a differential bundle; if $\mathsf q$ is a differential bundle then so is
$T(\mathsf q)=(T(q),T(+_q),T(0_q),c_E\circ T(\lambda))$; and in the tangent category of smooth
manifolds every vector bundle is a differential bundle.

## Depends on

- [Tangent structures and tangent categories](../tangent-structures/tangent-structure.md)

## Proof depends on

## Sources

- J. R. B. Cockett and G. S. H. Cruttwell, *Connections in tangent categories*, Theory and
  Applications of Categories 32 (2017), no. 26, 835–888: Definition 2.2 (differential bundles),
  Example 2.3(i), (iii) and (iv), the equalizer form recalled after Example 2.3, and
  Definition 2.5 (bundle morphisms and linear bundle morphisms) with the remark following it.
  [TAC](http://www.tac.mta.ca/tac/volumes/32/26/32-26abs.html).
- J. R. B. Cockett and G. S. H. Cruttwell, *Differential bundles and fibrations for tangent
  categories*, Cahiers de Topologie et Géométrie Différentielle Catégoriques 59 (2018), no. 1,
  10–92, Definition 2.3, where differential bundles are introduced without condition 2 and with
  the pullback of condition 5 required to be preserved by every $T^n$.
  [Published version](http://cahierstgdc.com/wp-content/uploads/2018/01/CockettCruttwell-LIX-1.pdf).
