# Expected Virion Output

Expected offspring virions through one cell type, from one free virion. During its
exponential lifetime, the virion initiates infections at `infectionRate`; each infected cell
has exponential lifetime with `removalRate` and emits virions at `productionRate`.
The two lifetimes are independent; both removal rates must be positive.
