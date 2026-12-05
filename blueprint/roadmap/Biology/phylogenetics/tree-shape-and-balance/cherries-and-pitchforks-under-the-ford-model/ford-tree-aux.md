# Ford Tree Aux

Ford's alpha-model tree with `k + 2` leaves, driven by noise `U`: from
`T₂`, each step bifurcates the Ford-selected edge (using the fresh uniform
`U (k + 2)`) and attaches the next leaf. Successive steps use distinct noise
coordinates, hence independent uniforms under `iIndepFun`.
