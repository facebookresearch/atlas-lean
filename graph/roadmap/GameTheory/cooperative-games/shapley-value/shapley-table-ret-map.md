# Ring homomorphisms commute with the table algorithm

For any ring homomorphism
`f : K →+* L` between fields and any table `t : Finset (Fin n) → K`,
`(shapleyTable fun S => f (t S)).ret = (shapleyTable t).ret.map f`.
