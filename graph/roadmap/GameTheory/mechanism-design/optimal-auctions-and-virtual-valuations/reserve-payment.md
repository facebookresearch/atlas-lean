# Payments of the second-price auction with reserve `r`

When the item is sold, the winner
`vickreyWinner b` pays the larger of the reserve and the highest other bid `vickreyPrice b`
(which is `0` when there is no other bidder, so a lone bidder facing a negative reserve pays `0`);
nobody else pays. When it is not sold, nobody pays.
